/*******************************************************************\

Module: Word-Level RTL Netlists of the Lean Front End

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The word-level RTL netlist produced by svsynth, and its translation
/// into a transition system

#include "lean_netlist.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/ieee_float.h>
#include <util/json.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/message.h>
#include <util/std_expr.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_bits.h>
#include <verilog/verilog_declared_type.h>
#include <verilog/verilog_types.h>

#include <algorithm>
#include <limits>
#include <set>

/*******************************************************************\

                         Reading the JSON

\*******************************************************************/

static const jsont &
member(const jsont &object, const std::string &key, const char *what)
{
  if(!object.is_object())
    throw ebmc_errort{} << "Lean netlist: " << what << " is not an object";
  const jsont &value = object[key];
  if(value.is_null())
    throw ebmc_errort{} << "Lean netlist: " << what << " without '" << key
                        << "'";
  return value;
}

static std::size_t json_size(const jsont &value, const char *what)
{
  if(!value.is_number())
    throw ebmc_errort{} << "Lean netlist: " << what << " is not a number";
  const auto &text = value.value;
  if(
    text.empty() || text.size() > 18 ||
    !std::all_of(
      text.begin(), text.end(), [](char c) { return c >= '0' && c <= '9'; }))
  {
    throw ebmc_errort{} << "Lean netlist: " << what
                        << " is not a natural number: " << text;
  }
  return std::stoull(text);
}

static mp_integer
integer_member(const jsont &object, const std::string &key, const char *what)
{
  const jsont &value = member(object, key, what);
  const auto &text = value.value;
  const std::size_t start = !text.empty() && text[0] == '-' ? 1 : 0;
  if(
    !value.is_number() || text.size() == start ||
    text.find_first_not_of("0123456789", start) != std::string::npos)
  {
    throw ebmc_errort{} << "Lean netlist: '" << key << "' of " << what
                        << " is not an integer";
  }
  return string2integer(text);
}

static std::size_t
size_member(const jsont &object, const std::string &key, const char *what)
{
  return json_size(member(object, key, what), what);
}

static std::string
string_member(const jsont &object, const std::string &key, const char *what)
{
  const jsont &value = member(object, key, what);
  if(!value.is_string())
    throw ebmc_errort{} << "Lean netlist: '" << key << "' of " << what
                        << " is not a string";
  return value.value;
}

/// a hexadecimal value, as svsynth prints the constants
static mp_integer hex_value(const std::string &text, const char *what)
{
  if(
    text.empty() || !std::all_of(
                      text.begin(),
                      text.end(),
                      [](char c)
                      {
                        return (c >= '0' && c <= '9') ||
                               (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
                      }))
  {
    throw ebmc_errort{} << "Lean netlist: " << what
                        << " is not a hexadecimal number: " << text;
  }
  return string2integer(text, 16);
}

static const json_arrayt &
array_member(const jsont &object, const std::string &key, const char *what)
{
  const jsont &value = member(object, key, what);
  if(!value.is_array())
    throw ebmc_errort{} << "Lean netlist: '" << key << "' of " << what
                        << " is not an array";
  return to_json_array(value);
}

static std::vector<std::size_t>
size_array_member(const jsont &object, const std::string &key, const char *what)
{
  std::vector<std::size_t> result;
  for(auto &element : array_member(object, key, what))
    result.push_back(json_size(element, what));
  return result;
}

lean_netlistt lean_netlistt::from_json(const jsont &json)
{
  lean_netlistt netlist;

  netlist.design = string_member(json, "design", "the netlist");

  for(auto &s : array_member(json, "signals", "the netlist"))
  {
    signalt signal;
    signal.name = string_member(s, "name", "a signal");
    signal.width = size_member(s, "width", "a signal");
    auto dir = string_member(s, "dir", "a signal");
    if(dir == "input")
      signal.direction = directiont::INPUT;
    else if(dir == "output")
      signal.direction = directiont::OUTPUT;
    else if(dir == "signal")
      signal.direction = directiont::NONE;
    else
      throw ebmc_errort{} << "Lean netlist: unknown direction " << dir;
    if(signal.width == 0)
      throw ebmc_errort{} << "Lean netlist: signal " << signal.name
                          << " has width 0";
    netlist.signals.push_back(std::move(signal));
  }

  for(auto &n : array_member(json, "nodes", "the netlist"))
  {
    nodet node;
    node.op = string_member(n, "op", "a node");
    node.width = size_member(n, "width", "a node");
    if(node.width == 0)
      throw ebmc_errort{} << "Lean netlist: node with width 0";

    if(node.op == "const")
      node.value = hex_value(string_member(n, "value", "a node"), "a constant");
    else if(node.op == "sig")
      node.signal = size_member(n, "signal", "a node");
    else
    {
      node.args = size_array_member(n, "args", "a node");
      if(node.op == "extract")
        node.lo = size_member(n, "lo", "a node");
      else if(node.op == "repl")
        node.count = size_member(n, "count", "a node");
      else if(node.op == "amux")
      {
        node.index = size_member(n, "index", "a node");
        node.default_ = size_member(n, "default", "a node");
      }
    }

    netlist.nodes.push_back(std::move(node));
  }

  for(auto &d : array_member(json, "drivers", "the netlist"))
  {
    drivert driver;
    driver.signal = size_member(d, "signal", "a driver");
    driver.lo = size_member(d, "lo", "a driver");
    driver.width = size_member(d, "width", "a driver");
    auto kind = string_member(d, "kind", "a driver");

    if(kind == "comb")
    {
      driver.kind = kindt::COMB;
      driver.node = size_member(d, "node", "a driver");
    }
    else if(kind == "dff")
    {
      driver.kind = kindt::DFF;
      driver.clock = size_member(d, "clock", "a driver");
      driver.posedge = string_member(d, "edge", "a driver") == "posedge";
      driver.d = size_member(d, "d", "a driver");
      for(auto &a : array_member(d, "async", "a driver"))
      {
        asynct async;
        async.cond = size_member(a, "cond", "an asynchronous control");
        async.active = size_member(a, "active", "an asynchronous control") != 0;
        async.value = size_member(a, "value", "an asynchronous control");
        driver.async.push_back(async);
      }
    }
    else if(kind == "latch")
    {
      driver.kind = kindt::LATCH;
      driver.enable = size_member(d, "enable", "a driver");
      driver.d = size_member(d, "d", "a driver");
    }
    else
      throw ebmc_errort{} << "Lean netlist: unknown driver kind " << kind;

    const jsont &init = d["init"];
    if(init.is_string())
      driver.init = hex_value(init.value, "an initial value");

    netlist.drivers.push_back(std::move(driver));
  }

  // optional
  if(json["nondet"].is_array())
    netlist.nondet = size_array_member(json, "nondet", "the netlist");

  return netlist;
}

void lean_netlistt::read_properties(const jsont &result)
{
  if(result["hidden"].is_array())
    hidden = size_array_member(result, "hidden", "the result");

  if(result["types"].is_array())
  {
    for(auto &type : to_json_array(result["types"]))
      types.push_back(type);

    for(auto &pair : array_member(result, "signal_types", "the result"))
    {
      if(!pair.is_array() || to_json_array(pair).size() != 2)
        throw ebmc_errort{} << "Lean netlist: malformed type of a signal";
      auto it = to_json_array(pair).begin();
      const auto signal = json_size(*it, "a signal");
      const auto type = json_size(*std::next(it), "a type");
      if(signal >= signals.size() || type >= types.size())
        throw ebmc_errort{} << "Lean netlist: type of an unknown signal, or "
                               "unknown type";
      signal_types[signal] = type;
    }
  }

  if(!result["properties"].is_array())
    return;

  for(auto &p : array_member(result, "properties", "the result"))
  {
    propertyt property;
    property.name = string_member(p, "name", "a property");
    property.kind = string_member(p, "kind", "a property");
    property.initial = p["initial"].is_true();
    property.description = string_member(p, "description", "a property");
    property.file = p["file"].value;
    property.line = p["line"].value;
    property.tree = member(p, "property", "a property");
    properties.push_back(std::move(property));
  }
}

/*******************************************************************\

                    The Translation into a Transition System

\*******************************************************************/

class lean_netlist_convertert
{
public:
  lean_netlist_convertert(
    const lean_netlistt &_netlist,
    const lean_netlist_optionst &_options,
    message_handlert &_message_handler)
    : netlist(_netlist), options(_options), message_handler(_message_handler)
  {
  }

  transition_systemt operator()();

protected:
  const lean_netlistt &netlist;
  const lean_netlist_optionst &options;
  message_handlert &message_handler;
  std::set<std::size_t> hidden, nondet;

  const irep_idt mode = "Verilog";
  const irep_idt module_identifier = "Verilog::$root";
  std::string instance_prefix; // Verilog::$root.TOP.
  std::string pretty_prefix;   // TOP.

  transition_systemt result;
  std::vector<symbol_exprt> signal_symbols;
  std::vector<exprt> node_exprs;
  exprt::operandst invar, init, trans;
  std::size_t enum_count = 0;

  static unsignedbv_typet bv(std::size_t width)
  {
    return unsignedbv_typet{width};
  }

  static std::size_t width(const exprt &expr)
  {
    if(expr.is_boolean())
      return 1;
    return to_bitvector_type(expr.type()).get_width();
  }

  /// the number of bits of a declared type
  static std::size_t width_of(const typet &type)
  {
    if(type.id() == ID_bv || type.id() == ID_floatbv)
      return to_bitvector_type(type).get_width();
    return numeric_cast_v<std::size_t>(verilog_bits(type));
  }

  /// The type of a signal: as with the Verilog front end, the lowered
  /// type of a single bit is Boolean.
  static typet signal_type(std::size_t width)
  {
    if(width == 1)
      return bool_typet{};
    else
      return bv(width);
  }

  /// the value of a signal as a bit vector, for the nodes
  static exprt as_bv(const exprt &expr)
  {
    return expr.is_boolean() ? from_bool(expr) : expr;
  }

  /// the constraint that the signal (or its next state) has the given
  /// bit-vector value
  static exprt define(const exprt &lhs, exprt value)
  {
    if(lhs.is_boolean())
      return equal_exprt{lhs, to_bool(value)};
    else
      return equal_exprt{lhs, std::move(value)};
  }

  static exprt to_bool(const exprt &expr)
  {
    // undo from_bool
    if(expr.id() == ID_typecast && to_typecast_expr(expr).op().is_boolean())
      return to_typecast_expr(expr).op();
    return notequal_exprt{expr, from_integer(0, expr.type())};
  }

  static exprt from_bool(exprt expr)
  {
    return typecast_exprt{std::move(expr), bv(1)};
  }

  static exprt to_signed(const exprt &expr)
  {
    return typecast_exprt{expr, signedbv_typet{width(expr)}};
  }

  static exprt all_ones(std::size_t w)
  {
    return from_integer(power(2, w) - 1, bv(w));
  }

  const exprt &node(std::size_t i) const
  {
    if(i >= node_exprs.size())
      throw ebmc_errort{} << "Lean netlist: reference to node " << i
                          << " before its definition";
    return node_exprs[i];
  }

  symbolt &
  new_symbol(const std::string &name, const std::string &base_name, typet type);
  void add_scopes(const std::string &name);
  typet declared_type(const jsont &);
  void create_signals();
  symbol_exprt auxiliary(exprt value, const std::string &name);
  exprt build_node(std::size_t i, const lean_netlistt::nodet &);
  exprt shift(const std::string &op, const exprt &a, const exprt &b);
  exprt exponentiation(
    std::size_t i,
    const exprt &a,
    const exprt &b,
    bool sa,
    bool sb);
  void build_nodes();
  exprt next_value(const lean_netlistt::drivert &);
  void convert_signal(
    std::size_t s,
    const std::vector<const lean_netlistt::drivert *> &);
  void initial_value(const exprt &state, const lean_netlistt::drivert &);
  exprt property_expr(const jsont &);
  exprt property_expr_rec(const jsont &);
  void create_properties();
};

/// the position of the last '.' in the name that is not within brackets
static std::size_t last_dot(const std::string &name)
{
  std::size_t depth = 0, result = std::string::npos;
  for(std::size_t i = 0; i < name.size(); i++)
  {
    if(name[i] == '[')
      depth++;
    else if(name[i] == ']' && depth != 0)
      depth--;
    else if(name[i] == '.' && depth == 0)
      result = i;
  }
  return result;
}

symbolt &lean_netlist_convertert::new_symbol(
  const std::string &name,
  const std::string &base_name,
  typet type)
{
  // The variables of packages (PKG::NAME) are named as by the Verilog
  // front end (Verilog::PKG::NAME), the others are in the top-level
  // instance.
  const bool in_package = name.find("::") != std::string::npos;
  symbolt symbol{
    in_package ? "Verilog::" + name : instance_prefix + name,
    std::move(type),
    mode};
  symbol.base_name = base_name;
  symbol.pretty_name = in_package ? name : pretty_prefix + name;
  symbol.module = module_identifier;

  auto insert_result = result.symbol_table.insert(std::move(symbol));
  if(!insert_result.second)
    throw ebmc_errort{} << "Lean netlist: duplicate name " << name;
  return insert_result.first;
}

/// Creates the symbols for the instances (and other scopes) that contain
/// the given name, so that hierarchical names such as main.u1.q can be
/// used in expressions given on the command line.
void lean_netlist_convertert::add_scopes(const std::string &name)
{
  auto dot = last_dot(name);
  if(dot == std::string::npos || name.find("::") != std::string::npos)
    return;

  auto scope = name.substr(0, dot);
  if(result.symbol_table.has_symbol(instance_prefix + scope))
    return;

  add_scopes(scope);

  auto scope_dot = last_dot(scope);
  auto base_name =
    scope_dot == std::string::npos ? scope : scope.substr(scope_dot + 1);
  auto &symbol =
    new_symbol(scope, base_name, typet{ID_verilog_module_instance});
  symbol.value = exprt{ID_verilog_module_instance};
}

/// The declared type of a signal, as lowered by the Verilog front end, for
/// the values in traces (verilog_declared_type.h). Creates the symbols of
/// the enums and their names. These are not in the module, and hence not
/// shown in traces.
typet lean_netlist_convertert::declared_type(const jsont &json)
{
  const auto kind = string_member(json, "kind", "a type");

  if(kind == "bit")
    return bool_typet{};
  else if(kind == "bits")
  {
    const auto width = size_member(json, "width", "a type");
    if(json["signed"].is_true())
      return signedbv_typet{width};
    else
      return bv(width);
  }
  else if(kind == "enum")
  {
    const auto base = declared_type(member(json, "base", "a type"));
    const std::string identifier =
      "Verilog::$enum" + std::to_string(enum_count++);

    verilog_enum_typet::enum_namest names;
    for(auto &n : array_member(json, "names", "an enum"))
    {
      const auto name = string_member(n, "name", "an enum");
      const auto value =
        hex_value(string_member(n, "value", "an enum"), "the value of an enum");

      symbolt symbol{identifier + "::" + name, base, mode};
      symbol.base_name = name;
      symbol.pretty_name = name;
      symbol.is_macro = true;
      // the value has the bits of the base type
      symbol.value =
        base.id() == ID_bool
          ? exprt{constant_exprt{value == 0 ? ID_false : ID_true, base}}
          : exprt{constant_exprt{integer2bvrep(value, width_of(base)), base}};

      verilog_enum_typet::enum_namet enum_name;
      enum_name.base_name(name);
      enum_name.identifier(symbol.name);
      names.push_back(std::move(enum_name));

      if(result.symbol_table.add(symbol))
        throw ebmc_errort{} << "Lean netlist: duplicate name " << name
                            << " in an enum";
    }

    type_symbolt type_symbol{
      identifier, verilog_enum_typet{base, std::move(names)}, mode};
    result.symbol_table.add(type_symbol);

    return verilog_enum_typet{base, irep_idt{identifier}}.annotated_base_type();
  }
  else if(kind == "struct" || kind == "union")
  {
    struct_union_typet::componentst components;
    for(auto &m : array_member(json, "members", "a type"))
    {
      components.emplace_back(
        string_member(m, "name", "a member"),
        declared_type(member(m, "type", "a member")));
    }
    if(components.empty())
      throw ebmc_errort{} << "Lean netlist: " << kind << " without members";
    return verilog_struct_union_typet{
      kind == "struct" ? ID_struct : ID_union, true, std::move(components)};
  }
  else if(kind == "array")
  {
    const auto left = integer_member(json, "left", "an array");
    const auto right = integer_member(json, "right", "an array");
    return verilog_array_typet{
      ID_verilog_packed_array,
      declared_type(member(json, "element", "an array")),
      (left < right ? right - left : left - right) + 1,
      std::min(left, right),
      left < right};
  }
  else if(kind == "event")
  {
    typet type = verilog_event_typet{}.encoding();
    type.set(ID_C_verilog_type, ID_verilog_event);
    return type;
  }
  else if(kind == "real")
    return ieee_float_spect::double_precision().to_type();
  else if(kind == "shortreal")
    return ieee_float_spect::single_precision().to_type();
  else
    throw ebmc_errort{} << "Lean netlist: unknown type " << kind;
}

void lean_netlist_convertert::create_signals()
{
  std::vector<typet> types;
  for(auto &type : netlist.types)
    types.push_back(declared_type(type));

  // the signals first, then the scopes, which must not clash with them
  for(auto &signal : netlist.signals)
  {
    auto dot = last_dot(signal.name);
    auto base_name =
      dot == std::string::npos ? signal.name : signal.name.substr(dot + 1);
    auto colons = base_name.rfind("::");
    if(colons != std::string::npos)
      base_name = base_name.substr(colons + 2);
    auto &symbol =
      new_symbol(signal.name, base_name, signal_type(signal.width));
    symbol.is_input = signal.direction == lean_netlistt::directiont::INPUT;
    symbol.is_output = signal.direction == lean_netlistt::directiont::OUTPUT;
    symbol.is_auxiliary = hidden.count(signal_symbols.size()) != 0;

    // without the declared type, which is only an annotation of the symbol
    const auto symbol_expr = symbol.symbol_expr();

    const auto type_it = netlist.signal_types.find(signal_symbols.size());
    if(type_it != netlist.signal_types.end())
    {
      const auto &declared_type = types[type_it->second];
      if(width_of(declared_type) != signal.width)
        throw ebmc_errort{} << "Lean netlist: the type of signal "
                            << signal.name << " has the wrong width";
      set_verilog_declared_type(symbol.type, declared_type);
    }

    signal_symbols.push_back(symbol_expr);
  }

  for(auto &signal : netlist.signals)
    add_scopes(signal.name);
}

/// A wire for a value that is used more than once, so that the
/// expressions stay as small as the netlist
symbol_exprt
lean_netlist_convertert::auxiliary(exprt value, const std::string &name)
{
  auto &symbol = new_symbol(name, name, value.type());
  symbol.is_auxiliary = true;
  auto symbol_expr = symbol.symbol_expr();
  invar.push_back(equal_exprt{symbol_expr, std::move(value)});
  return symbol_expr;
}

exprt lean_netlist_convertert::shift(
  const std::string &op,
  const exprt &a,
  const exprt &b)
{
  const auto w = width(a);
  const auto wb = width(b);

  exprt shifted;
  if(op == "shl")
    shifted = shl_exprt{a, b};
  else if(op == "lshr")
    shifted = lshr_exprt{a, b};
  else // ashr
    shifted = typecast_exprt{ashr_exprt{to_signed(a), b}, a.type()};

  // Can the distance be the width or more? The netlist gives 0 for
  // shl and lshr, and the sign for ashr (lean/systemverilog/synthesis/Rtl.lean).
  if(wb < std::numeric_limits<std::size_t>::digits && power(2, wb) <= w)
    return shifted;

  exprt overflow;
  if(op == "ashr")
  {
    overflow = typecast_exprt{
      ashr_exprt{to_signed(a), from_integer(w - 1, b.type())}, a.type()};
  }
  else
    overflow = from_integer(0, a.type());

  return if_exprt{
    binary_relation_exprt{b, ID_ge, from_integer(w, b.type())},
    std::move(overflow),
    std::move(shifted)};
}

/// a ** b (1800-2023 Table 11-4) at the width of a, by squaring;
/// sa and sb are the signedness of a and b
exprt lean_netlist_convertert::exponentiation(
  std::size_t i,
  const exprt &a,
  const exprt &b,
  bool sa,
  bool sb)
{
  const auto w = width(a);
  const auto wb = width(b);
  const auto one = from_integer(1, a.type());
  const std::string prefix = "$n" + std::to_string(i) + ".";

  // the non-negative part of the exponent
  const std::size_t bits = sb ? wb - 1 : wb;
  exprt result = one;
  exprt square = a;

  for(std::size_t k = 0; k < bits; k++)
  {
    if(k != 0)
    {
      square = auxiliary(
        mult_exprt{square, square}, prefix + "square" + std::to_string(k));
    }

    result = mult_exprt{
      result, if_exprt{to_bool(extractbits_exprt{b, k, bv(1)}), square, one}};

    result = auxiliary(result, prefix + "power" + std::to_string(k));
  }

  if(!sb)
    return result;

  // a negative exponent: 1 for a = 1, +-1 for a = -1, else 0
  exprt negative;
  const auto odd = to_bool(extractbits_exprt{b, 0, bv(1)});
  if(sa)
  {
    negative = if_exprt{
      equal_exprt{a, one},
      one,
      if_exprt{
        equal_exprt{a, all_ones(w)},
        if_exprt{odd, all_ones(w), one},
        from_integer(0, a.type())}};
  }
  else
  {
    negative = if_exprt{equal_exprt{a, one}, one, from_integer(0, a.type())};
  }

  return if_exprt{
    to_bool(extractbits_exprt{b, wb - 1, bv(1)}),
    std::move(negative),
    std::move(result)};
}

exprt lean_netlist_convertert::build_node(
  std::size_t i,
  const lean_netlistt::nodet &n)
{
  const auto &op = n.op;
  const auto type = bv(n.width);

  auto arg = [this, &n](std::size_t k) -> const exprt &
  {
    if(k >= n.args.size())
      throw ebmc_errort{} << "Lean netlist: operator " << n.op
                          << " with too few operands";
    return node(n.args[k]);
  };

  auto check_width = [&n](const exprt &e)
  {
    if(width(e) != n.width)
      throw ebmc_errort{} << "Lean netlist: operator " << n.op
                          << " with an operand of the wrong width";
  };

  if(op == "const")
    return from_integer(n.value, type);
  else if(op == "sig")
  {
    if(n.signal >= signal_symbols.size())
      throw ebmc_errort{} << "Lean netlist: unknown signal " << n.signal;
    const auto &symbol = signal_symbols[n.signal];
    if(width(symbol) != n.width)
      throw ebmc_errort{} << "Lean netlist: signal read of the wrong width";
    return as_bv(symbol);
  }
  else if(op == "not")
    return bitnot_exprt{arg(0)};
  else if(op == "neg")
    return unary_minus_exprt{arg(0), type};
  else if(op == "redand")
    return from_bool(reduction_and_exprt{arg(0)});
  else if(op == "redor")
    return from_bool(reduction_or_exprt{arg(0)});
  else if(op == "redxor")
    return from_bool(reduction_xor_exprt{arg(0)});
  else if(
    op == "and" || op == "or" || op == "xor" || op == "add" || op == "sub" ||
    op == "mul" || op == "udiv" || op == "sdiv" || op == "umod" || op == "smod")
  {
    const auto &a = arg(0);
    const auto &b = arg(1);
    check_width(a);
    check_width(b);

    if(op == "and")
      return bitand_exprt{a, b};
    else if(op == "or")
      return bitor_exprt{a, b};
    else if(op == "xor")
      return bitxor_exprt{a, b};
    else if(op == "add")
      return plus_exprt{a, b};
    else if(op == "sub")
      return minus_exprt{a, b};
    else if(op == "mul")
      return mult_exprt{a, b};

    // Division by zero gives all ones, the remainder by zero the dividend
    // (lean/systemverilog/synthesis/Rtl.lean, evalRaw).
    const auto b_zero = equal_exprt{b, from_integer(0, type)};
    if(op == "udiv")
      return if_exprt{b_zero, all_ones(n.width), div_exprt{a, b}};
    else if(op == "umod")
      return if_exprt{b_zero, a, mod_exprt{a, b}};
    else if(op == "sdiv")
    {
      return if_exprt{
        b_zero,
        all_ones(n.width),
        typecast_exprt{div_exprt{to_signed(a), to_signed(b)}, type}};
    }
    else // smod: the sign of the dividend, as with % in C
    {
      return if_exprt{
        b_zero, a, typecast_exprt{mod_exprt{to_signed(a), to_signed(b)}, type}};
    }
  }
  else if(
    op == "eq" || op == "ult" || op == "ule" || op == "slt" || op == "sle")
  {
    const auto &a = arg(0);
    const auto &b = arg(1);
    if(width(a) != width(b))
      throw ebmc_errort{} << "Lean netlist: comparison of different widths";

    if(op == "eq")
      return from_bool(equal_exprt{a, b});
    else if(op == "ult")
      return from_bool(binary_relation_exprt{a, ID_lt, b});
    else if(op == "ule")
      return from_bool(binary_relation_exprt{a, ID_le, b});
    else if(op == "slt")
      return from_bool(
        binary_relation_exprt{to_signed(a), ID_lt, to_signed(b)});
    else // sle
      return from_bool(
        binary_relation_exprt{to_signed(a), ID_le, to_signed(b)});
  }
  else if(op == "shl" || op == "lshr" || op == "ashr")
  {
    check_width(arg(0));
    return shift(op, arg(0), arg(1));
  }
  else if(op == "pow.uu" || op == "pow.us" || op == "pow.su" || op == "pow.ss")
  {
    check_width(arg(0));
    return exponentiation(i, arg(0), arg(1), op[4] == 's', op[5] == 's');
  }
  else if(op == "mux")
  {
    check_width(arg(1));
    check_width(arg(2));
    return if_exprt{to_bool(arg(0)), arg(1), arg(2)};
  }
  else if(op == "concat")
  {
    // most significant first, as in CBMC
    exprt::operandst operands;
    std::size_t sum = 0;
    for(std::size_t k = 0; k < n.args.size(); k++)
    {
      operands.push_back(arg(k));
      sum += width(operands.back());
    }
    if(operands.empty() || sum != n.width)
      throw ebmc_errort{} << "Lean netlist: concatenation of the wrong width";
    if(operands.size() == 1)
      return operands.front();
    return concatenation_exprt{std::move(operands), type};
  }
  else if(op == "extract")
  {
    const auto &a = arg(0);
    if(n.lo + n.width > width(a))
      throw ebmc_errort{} << "Lean netlist: extract out of range";
    if(n.lo == 0 && n.width == width(a))
      return a;
    return extractbits_exprt{a, n.lo, type};
  }
  else if(op == "zext")
    return typecast_exprt::conditional_cast(arg(0), type);
  else if(op == "sext")
  {
    const auto &a = arg(0);
    if(width(a) == n.width)
      return a;
    return typecast_exprt{
      typecast_exprt{to_signed(a), signedbv_typet{n.width}}, type};
  }
  else if(op == "repl")
  {
    const auto &a = arg(0);
    if(n.count == 0 || n.count * width(a) != n.width)
      throw ebmc_errort{} << "Lean netlist: replication of the wrong width";
    if(n.count == 1)
      return a;
    return concatenation_exprt{exprt::operandst(n.count, a), type};
  }
  else if(op == "amux")
  {
    // element i of a flattened array, the default when out of range
    const auto &index = node(n.index);
    exprt result = node(n.default_);
    check_width(result);
    const auto wi = width(index);
    for(std::size_t k = n.args.size(); k-- > 0;)
    {
      check_width(arg(k));
      if(wi < std::numeric_limits<std::size_t>::digits && power(2, wi) <= k)
        continue; // not reachable with the index
      result = if_exprt{
        equal_exprt{index, from_integer(k, index.type())}, arg(k), result};
    }
    return result;
  }
  else
    throw ebmc_errort{} << "Lean netlist: unknown operator " << op;
}

void lean_netlist_convertert::build_nodes()
{
  const auto &nodes = netlist.nodes;

  // The number of uses of each node in the transition system; the clocks
  // of registers are not used (every transition is a clock tick).
  std::vector<std::size_t> uses(nodes.size(), 0);

  auto use = [&uses](std::size_t i)
  {
    if(i < uses.size())
      uses[i]++;
  };

  for(auto &driver : netlist.drivers)
  {
    switch(driver.kind)
    {
    case lean_netlistt::kindt::COMB:
      use(driver.node);
      break;
    case lean_netlistt::kindt::DFF:
      use(driver.d);
      for(auto &async : driver.async)
      {
        use(async.cond);
        use(async.value);
      }
      break;
    case lean_netlistt::kindt::LATCH:
      use(driver.enable);
      use(driver.d);
      break;
    }
  }

  for(std::size_t k = nodes.size(); k-- > 0;)
  {
    if(uses[k] == 0)
      continue;
    for(auto a : nodes[k].args)
    {
      if(a >= k)
        throw ebmc_errort{} << "Lean netlist: the nodes are not in "
                               "topological order";
      use(a);
    }
    if(nodes[k].op == "amux")
    {
      use(nodes[k].index);
      use(nodes[k].default_);
    }
  }

  node_exprs.reserve(nodes.size());

  for(std::size_t i = 0; i < nodes.size(); i++)
  {
    const auto &n = nodes[i];

    if(uses[i] == 0)
    {
      // not needed
      node_exprs.push_back(from_integer(0, bv(n.width)));
      continue;
    }

    auto expr = build_node(i, n);

    if(width(expr) != n.width)
      throw ebmc_errort{} << "Lean netlist: node " << i
                          << " has the wrong width";

    // Values used more than once get a wire, so that the expressions
    // are not trees of the size of the unfolded netlist.
    if(uses[i] >= 2 && n.op != "const" && n.op != "sig")
      expr = auxiliary(std::move(expr), "$n" + std::to_string(i));

    node_exprs.push_back(std::move(expr));
  }
}

/// The value of a register after the transition: the value of the first
/// active asynchronous control, otherwise d. The controls are sampled like
/// the data, which is what EBMC does for the Verilog front end.
exprt lean_netlist_convertert::next_value(const lean_netlistt::drivert &driver)
{
  exprt value = node(driver.d);
  if(width(value) != driver.width)
    throw ebmc_errort{} << "Lean netlist: register input of the wrong width";

  for(auto it = driver.async.rbegin(); it != driver.async.rend(); it++)
  {
    const auto &cond = node(it->cond);
    const auto &control_value = node(it->value);
    if(width(cond) != 1 || width(control_value) != driver.width)
      throw ebmc_errort{} << "Lean netlist: asynchronous control of the "
                             "wrong width";
    exprt active = it->active ? to_bool(cond) : not_exprt{to_bool(cond)};
    value = if_exprt{std::move(active), control_value, std::move(value)};
  }

  return value;
}

/// the bits [lo, lo + width) of the given bit vector or Boolean, as a
/// bit vector
static exprt extract(const exprt &expr, std::size_t lo, std::size_t width)
{
  if(expr.is_boolean())
    return typecast_exprt{expr, unsignedbv_typet{1}};
  if(lo == 0 && width == to_bitvector_type(expr.type()).get_width())
    return expr;
  return extractbits_exprt{expr, lo, unsignedbv_typet{width}};
}

/// the concatenation of the slices, given least significant first
static exprt compose(exprt::operandst slices, std::size_t width)
{
  const unsignedbv_typet type{width};
  if(slices.size() == 1)
    return std::move(slices.front());
  std::reverse(slices.begin(), slices.end());
  return concatenation_exprt{std::move(slices), type};
}

void lean_netlist_convertert::initial_value(
  const exprt &state,
  const lean_netlistt::drivert &driver)
{
  // The initial values of the auxiliary registers ($past) are not those
  // of the design.
  if(options.ignore_initial && hidden.count(driver.signal) == 0)
    return;

  std::optional<mp_integer> value = driver.init;
  if(!value.has_value() && options.initial_zero)
    value = 0;

  if(value.has_value())
  {
    init.push_back(equal_exprt{
      extract(state, driver.lo, driver.width),
      from_integer(*value, unsignedbv_typet{driver.width})});
  }
}

void lean_netlist_convertert::convert_signal(
  std::size_t s,
  const std::vector<const lean_netlistt::drivert *> &drivers)
{
  const auto &signal = netlist.signals[s];
  const auto &symbol_expr = signal_symbols[s];
  auto &symbol =
    result.symbol_table.get_writeable_ref(symbol_expr.identifier());

  if(
    signal.direction == lean_netlistt::directiont::INPUT ||
    nondet.count(s) != 0)
  {
    // inputs and free signals are not constrained
    if(!drivers.empty())
      throw ebmc_errort{} << "Lean netlist: input or free signal "
                          << signal.name << " has a driver";
    return;
  }

  // the drivers must partition the bits
  std::size_t next_lo = 0;
  bool all_comb = true, all_dff = true;
  for(auto driver : drivers)
  {
    if(driver->lo != next_lo || driver->width == 0)
      throw ebmc_errort{} << "Lean netlist: the drivers of " << signal.name
                          << " do not partition its bits";
    next_lo += driver->width;
    if(driver->kind != lean_netlistt::kindt::COMB)
      all_comb = false;
    if(driver->kind != lean_netlistt::kindt::DFF)
      all_dff = false;
  }

  if(next_lo != signal.width)
    throw ebmc_errort{} << "Lean netlist: the drivers of " << signal.name
                        << " do not partition its bits";

  const auto w = signal.width;

  if(all_comb)
  {
    // a wire
    exprt::operandst slices;
    for(auto driver : drivers)
    {
      slices.push_back(node(driver->node));
      if(width(slices.back()) != driver->width)
        throw ebmc_errort{} << "Lean netlist: driver of the wrong width";
    }
    invar.push_back(define(symbol_expr, compose(std::move(slices), w)));
  }
  else if(all_dff)
  {
    // a register
    symbol.is_state_var = true;
    exprt::operandst slices;
    for(auto driver : drivers)
    {
      slices.push_back(next_value(*driver));
      initial_value(symbol_expr, *driver);
    }
    trans.push_back(
      define(next_symbol_exprt{symbol_expr}, compose(std::move(slices), w)));
  }
  else
  {
    // Latches, or a mix of kinds: the signal is a wire, and the values
    // that are kept from one transition to the next are in a separate
    // state variable NAME$state. A latch is transparent: while enabled,
    // it has the value of its input in the same state.
    auto &state_symbol = new_symbol(
      signal.name + "$state",
      id2string(symbol.base_name) + "$state",
      symbol_expr.type());
    state_symbol.is_state_var = true;
    state_symbol.is_auxiliary = true;
    const auto state = state_symbol.symbol_expr();

    exprt::operandst values, next_values;
    for(auto driver : drivers)
    {
      auto held = extract(state, driver->lo, driver->width);

      switch(driver->kind)
      {
      case lean_netlistt::kindt::COMB:
        values.push_back(node(driver->node));
        next_values.push_back(extract(symbol_expr, driver->lo, driver->width));
        break;

      case lean_netlistt::kindt::DFF:
        values.push_back(held);
        next_values.push_back(next_value(*driver));
        initial_value(state, *driver);
        break;

      case lean_netlistt::kindt::LATCH:
      {
        const auto &enable = node(driver->enable);
        const auto &d = node(driver->d);
        if(width(d) != driver->width)
          throw ebmc_errort{} << "Lean netlist: latch input of the wrong width";
        if(width(enable) == 1)
          values.push_back(if_exprt{to_bool(enable), d, held});
        else if(width(enable) == driver->width)
        {
          // one enable per bit
          values.push_back(bitor_exprt{
            bitand_exprt{enable, d}, bitand_exprt{bitnot_exprt{enable}, held}});
        }
        else
          throw ebmc_errort{} << "Lean netlist: latch enable of the wrong "
                                 "width";
        next_values.push_back(extract(symbol_expr, driver->lo, driver->width));
        initial_value(state, *driver);
        break;
      }
      }

      if(width(values.back()) != driver->width)
        throw ebmc_errort{} << "Lean netlist: driver of the wrong width";
    }

    invar.push_back(define(symbol_expr, compose(std::move(values), w)));
    trans.push_back(
      define(next_symbol_exprt{state}, compose(std::move(next_values), w)));
  }
}

transition_systemt lean_netlist_convertert::operator()()
{
  pretty_prefix = netlist.design + ".";
  instance_prefix = id2string(module_identifier) + "." + pretty_prefix;

  for(auto s : netlist.hidden)
    hidden.insert(s);

  for(auto s : netlist.nondet)
  {
    if(s >= netlist.signals.size())
      throw ebmc_errort{} << "Lean netlist: unknown free signal " << s;
    nondet.insert(s);
  }

  // the instance of the top-level module, as $root.TOP
  {
    symbolt instance{
      id2string(module_identifier) + "." + netlist.design,
      typet{ID_verilog_module_instance},
      mode};
    instance.base_name = netlist.design;
    instance.pretty_name = netlist.design;
    instance.module = module_identifier;
    instance.value = exprt{ID_verilog_module_instance};
    result.symbol_table.add(instance);
  }

  create_signals();
  build_nodes();

  std::vector<std::vector<const lean_netlistt::drivert *>> drivers_of(
    netlist.signals.size());

  for(auto &driver : netlist.drivers)
  {
    if(driver.signal >= netlist.signals.size())
      throw ebmc_errort{} << "Lean netlist: driver of unknown signal "
                          << driver.signal;
    drivers_of[driver.signal].push_back(&driver);
  }

  for(std::size_t s = 0; s < netlist.signals.size(); s++)
  {
    auto &drivers = drivers_of[s];
    std::sort(
      drivers.begin(),
      drivers.end(),
      [](const lean_netlistt::drivert *a, const lean_netlistt::drivert *b)
      { return a->lo < b->lo; });
    convert_signal(s, drivers);
  }

  // the module symbol, with the ports of the top-level module
  module_typet module_type;

  for(std::size_t s = 0; s < netlist.signals.size(); s++)
  {
    const auto &signal = netlist.signals[s];
    if(signal.direction == lean_netlistt::directiont::NONE)
      continue;
    const auto &symbol =
      result.symbol_table.lookup_ref(signal_symbols[s].identifier());
    module_type.ports().emplace_back(
      symbol.name,
      symbol.base_name,
      symbol.type,
      signal.direction == lean_netlistt::directiont::INPUT ? ID_input
                                                           : ID_output);
  }

  symbolt module_symbol{module_identifier, module_type, mode};
  module_symbol.base_name = "$root";
  module_symbol.pretty_name = "$root";
  module_symbol.module = module_identifier;
  module_symbol.value = transt{
    ID_trans,
    conjunction(invar),
    conjunction(init),
    conjunction(trans),
    module_type};

  result.symbol_table.add(module_symbol);

  create_properties();

  result.main_symbol = &result.symbol_table.lookup_ref(module_identifier);
  result.trans_expr = to_trans_expr(result.main_symbol->value);

  return std::move(result);
}

/*******************************************************************\

                              Properties

\*******************************************************************/

/// a property that cannot be translated
struct lean_unsupported_propertyt
{
  std::string reason;
};

static bool is_sva_sequence(const exprt &expr)
{
  return expr.type().id() == ID_verilog_sva_sequence;
}

static bool is_sva_property(const exprt &expr)
{
  return expr.type().id() == ID_verilog_sva_property;
}

/// As the type checker of the Verilog front end: a Boolean where a
/// sequence is required is a sequence of length 1 (1800-2017 16.7).
static exprt require_sequence(exprt expr)
{
  if(is_sva_sequence(expr))
    return expr;
  if(is_sva_property(expr))
    throw lean_unsupported_propertyt{"a property where a sequence is required"};
  return sva_boolean_exprt{std::move(expr), verilog_sva_sequence_typet{}};
}

/// As the type checker of the Verilog front end: a sequence where a
/// property is required is a sequence property (1800-2017 16.12.2), weak
/// or strong depending on its use.
static exprt require_property(exprt expr)
{
  if(is_sva_sequence(expr))
    return sva_sequence_property_exprt{std::move(expr)};
  return expr;
}

/// 1800-2017 16.12.2: sequence properties are strong in cover statements
/// and weak otherwise, and flip below a negation (as in the Verilog front
/// end)
static void set_default_sequence_semantics(exprt &expr, bool strong)
{
  if(expr.id() == ID_sva_sequence_property)
    expr.id(strong ? ID_sva_implicit_strong : ID_sva_implicit_weak);
  else if(expr.id() == ID_sva_not)
    set_default_sequence_semantics(to_sva_not_expr(expr).op(), !strong);
  else
  {
    for(auto &op : expr.operands())
      set_default_sequence_semantics(op, strong);
  }
}

static const jsont &tree_member(const jsont &tree, const std::string &key)
{
  return member(tree, key, "a property");
}

static bool tree_flag(const jsont &tree, const std::string &key)
{
  return tree[key].is_true();
}

static constant_exprt
tree_number(const jsont &tree, const std::string &key, const typet &type)
{
  return from_integer(size_member(tree, key, "a property"), type);
}

/// the upper bound of a range: a number, or $ for an unbounded range
static exprt tree_upper(const jsont &tree, const typet &type)
{
  const jsont &hi = tree["hi"];
  if(hi.is_string() && hi.value == "$")
    return infinity_exprt{type};
  return tree_number(tree, "hi", type);
}

exprt lean_netlist_convertert::property_expr(const jsont &tree)
{
  auto result = property_expr_rec(tree);

  // the types, as given by the Verilog type checker
  static const std::set<std::string> sequence_operators = {
    "delay", "rep", "intersect", "within", "throughout", "first_match"};

  const auto op = string_member(tree, "op", "a property");
  if(sequence_operators.count(op) != 0)
    result.type() = verilog_sva_sequence_typet{};
  else if(op != "bool" && op != "and" && op != "or")
    result.type() = verilog_sva_property_typet{};

  return result;
}

exprt lean_netlist_convertert::property_expr_rec(const jsont &tree)
{
  const auto op = string_member(tree, "op", "a property");

  std::vector<exprt> args;
  if(tree["args"].is_array())
  {
    for(auto &arg : to_json_array(tree["args"]))
      args.push_back(property_expr(arg));
  }

  auto arg = [&args, &op](std::size_t k) -> exprt &
  {
    if(k >= args.size())
      throw ebmc_errort{} << "Lean netlist: property operator " << op
                          << " with too few operands";
    return args[k];
  };

  const bool has_hi = !tree["hi"].is_null();
  const natural_typet natural;
  const integer_typet integer;

  if(op == "bool")
  {
    const auto s = size_member(tree, "signal", "a property");
    if(s >= signal_symbols.size() || !signal_symbols[s].is_boolean())
      throw ebmc_errort{} << "Lean netlist: property leaf of the wrong width";
    return signal_symbols[s];
  }
  else if(op == "not")
    return sva_not_exprt{require_property(arg(0))};
  else if(op == "and" || op == "or")
  {
    // sequences if both operands are sequences or Booleans
    if(!is_sva_property(arg(0)) && !is_sva_property(arg(1)))
    {
      auto lhs = require_sequence(arg(0)), rhs = require_sequence(arg(1));
      if(op == "and")
        return sva_and_exprt{lhs, rhs, verilog_sva_sequence_typet{}};
      else
        return sva_or_exprt{lhs, rhs, verilog_sva_sequence_typet{}};
    }
    auto lhs = require_property(arg(0)), rhs = require_property(arg(1));
    if(op == "and")
      return sva_and_exprt{lhs, rhs, verilog_sva_property_typet{}};
    else
      return sva_or_exprt{lhs, rhs, verilog_sva_property_typet{}};
  }
  else if(op == "implies")
  {
    return sva_implies_exprt{
      require_property(arg(0)), require_property(arg(1))};
  }
  else if(op == "iff")
    return sva_iff_exprt{require_property(arg(0)), require_property(arg(1))};
  else if(op == "intersect")
  {
    return sva_sequence_intersect_exprt{
      require_sequence(arg(0)), require_sequence(arg(1))};
  }
  else if(op == "within")
  {
    return sva_sequence_within_exprt{
      require_sequence(arg(0)), require_sequence(arg(1))};
  }
  else if(op == "throughout")
    return sva_sequence_throughout_exprt{arg(0), require_sequence(arg(1))};
  else if(op == "first_match")
    return sva_sequence_first_match_exprt{require_sequence(arg(0))};
  else if(op == "strong")
    return sva_strong_exprt{ID_sva_strong, require_sequence(arg(0))};
  else if(op == "weak")
    return sva_weak_exprt{ID_sva_weak, require_sequence(arg(0))};
  else if(op == "implication" || op == "followed_by")
  {
    const bool overlap = tree_flag(tree, "overlap");
    auto lhs = require_sequence(arg(0));
    auto rhs = require_property(arg(1));
    if(op == "implication" && overlap)
      return sva_overlapped_implication_exprt{lhs, rhs};
    else if(op == "implication")
      return sva_non_overlapped_implication_exprt{lhs, rhs};
    else
    {
      return sva_followed_by_exprt{
        lhs,
        overlap ? ID_sva_overlapped_followed_by
                : ID_sva_nonoverlapped_followed_by,
        rhs};
    }
  }
  else if(op == "if")
  {
    exprt false_case =
      args.size() >= 3 ? require_property(arg(2)) : exprt{nil_exprt{}};
    return sva_if_exprt{arg(0), require_property(arg(1)), false_case};
  }
  else if(op == "delay")
  {
    const jsont &lhs_tree = tree["lhs"];
    exprt lhs = lhs_tree.is_null() ? exprt{nil_exprt{}}
                                   : require_sequence(property_expr(lhs_tree));
    auto rhs = require_sequence(property_expr(tree_member(tree, "rhs")));
    auto from = tree_number(tree, "lo", integer);
    if(!has_hi)
      return sva_cycle_delay_exprt{lhs, from, rhs};
    return sva_cycle_delay_exprt{lhs, from, tree_upper(tree, integer), rhs};
  }
  else if(op == "rep")
  {
    const auto kind = string_member(tree, "kind", "a repetition");
    auto from = tree_number(tree, "lo", integer);
    if(kind == "star")
    {
      auto x = require_sequence(arg(0));
      if(!has_hi)
        return sva_sequence_repetition_star_exprt{x, from};
      const auto to = tree_upper(tree, integer);
      if(to.id() == ID_infinity)
        return sva_sequence_repetition_star_exprt{
          x, from, infinity_exprt{integer}};
      return sva_sequence_repetition_star_exprt{x, from, to_constant_expr(to)};
    }
    // goto and nonconsecutive repetitions of a Boolean
    if(is_sva_sequence(arg(0)) || is_sva_property(arg(0)))
      throw lean_unsupported_propertyt{"a repetition of a sequence"};
    const irep_idt id = kind == "goto"
                          ? ID_sva_sequence_goto_repetition
                          : ID_sva_sequence_non_consecutive_repetition;
    if(!has_hi)
      return sva_sequence_repetition_exprt{arg(0), id, from};
    const auto to = tree_upper(tree, integer);
    if(to.id() == ID_infinity)
      return sva_sequence_repetition_exprt{
        arg(0), id, from, infinity_exprt{integer}};
    return sva_sequence_repetition_exprt{
      arg(0), id, from, to_constant_expr(to)};
  }
  else if(op == "nexttime")
  {
    const bool strong = tree_flag(tree, "strong");
    auto x = require_property(arg(0));
    if(tree["n"].is_null())
    {
      if(strong)
        return sva_s_nexttime_exprt{x};
      return sva_nexttime_exprt{x};
    }
    auto n = tree_number(tree, "n", natural);
    if(strong)
      return sva_indexed_s_nexttime_exprt{n, x};
    return sva_indexed_nexttime_exprt{n, x};
  }
  else if(op == "always")
  {
    const bool strong = tree_flag(tree, "strong");
    auto x = require_property(arg(0));
    if(tree["lo"].is_null())
    {
      if(strong)
        throw lean_unsupported_propertyt{"s_always without a range"};
      return sva_always_exprt{x};
    }
    auto from = tree_number(tree, "lo", natural);
    auto to = has_hi ? tree_upper(tree, natural) : exprt{from};
    if(strong)
    {
      if(to.id() == ID_infinity)
        throw lean_unsupported_propertyt{"s_always with an unbounded range"};
      return sva_s_always_exprt{from, to_constant_expr(to), x};
    }
    return sva_ranged_always_exprt{from, to, x};
  }
  else if(op == "eventually")
  {
    const bool strong = tree_flag(tree, "strong");
    auto x = require_property(arg(0));
    if(tree["lo"].is_null())
    {
      if(!strong)
        throw lean_unsupported_propertyt{"eventually without a range"};
      return sva_s_eventually_exprt{x};
    }
    auto from = tree_number(tree, "lo", natural);
    auto to = has_hi ? tree_upper(tree, natural) : exprt{from};
    if(strong)
      return sva_ranged_s_eventually_exprt{from, to, x};
    if(to.id() == ID_infinity)
      throw lean_unsupported_propertyt{"eventually with an unbounded range"};
    return sva_eventually_exprt{from, to_constant_expr(to), x};
  }
  else if(op == "until")
  {
    const bool strong = tree_flag(tree, "strong");
    const bool with = tree_flag(tree, "with");
    auto lhs = require_property(arg(0)), rhs = require_property(arg(1));
    if(with)
    {
      if(strong)
        return sva_s_until_with_exprt{lhs, rhs};
      return sva_until_with_exprt{lhs, rhs};
    }
    if(strong)
      return sva_s_until_exprt{lhs, rhs};
    return sva_until_exprt{lhs, rhs};
  }
  else if(op == "abort")
  {
    const bool accept = tree_flag(tree, "accept");
    const bool sync = tree_flag(tree, "sync");
    const irep_idt id = accept
                          ? (sync ? ID_sva_sync_accept_on : ID_sva_accept_on)
                          : (sync ? ID_sva_sync_reject_on : ID_sva_reject_on);
    return sva_abort_exprt{id, arg(0), require_property(arg(1))};
  }
  else if(op == "disable_iff")
    return sva_disable_iff_exprt{arg(0), require_property(arg(1))};
  else
    throw lean_unsupported_propertyt{"the operator " + op};
}

void lean_netlist_convertert::create_properties()
{
  messaget message{message_handler};

  for(auto &property : netlist.properties)
  {
    const std::string name = pretty_prefix + property.name;

    exprt cond;
    try
    {
      cond = require_property(property_expr(property.tree));
    }
    catch(const lean_unsupported_propertyt &e)
    {
      message.warning() << "the property " << name << " is not supported ("
                        << e.reason << "): ignored" << messaget::eom;
      continue;
    }

    const bool cover = property.kind == "cover";

    // assertions and assumptions have an implicit 'always', as in the
    // Verilog front end
    if(!property.initial && !cover && cond.id() != ID_sva_always)
      cond = sva_always_exprt{cond};

    if(property.kind == "assume")
      cond = sva_assume_exprt{cond};
    else if(cover)
      cond = sva_cover_exprt{cond};

    set_default_sequence_semantics(cond, cover);

    // labels may clash with other names
    std::string identifier = instance_prefix + property.name;
    for(std::size_t k = 2; result.symbol_table.has_symbol(identifier); k++)
      identifier = instance_prefix + property.name + "#" + std::to_string(k);

    symbolt symbol{identifier, bool_typet{}, mode};
    symbol.base_name = property.name.substr(last_dot(property.name) + 1);
    symbol.pretty_name =
      pretty_prefix + identifier.substr(instance_prefix.size());
    symbol.module = module_identifier;
    symbol.is_property = true;
    symbol.value = std::move(cond);
    if(!property.file.empty())
    {
      symbol.location.set_file(property.file);
      symbol.location.set_line(property.line);
    }
    symbol.location.set_comment(property.description);
    result.symbol_table.add(std::move(symbol));
  }
}

transition_systemt lean_netlist_to_transition_system(
  const lean_netlistt &netlist,
  const lean_netlist_optionst &options,
  message_handlert &message_handler)
{
  return lean_netlist_convertert{netlist, options, message_handler}();
}
