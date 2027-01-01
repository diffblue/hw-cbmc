/*******************************************************************\

Module: SMV Language Type Checking

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "smv_typecheck.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/prefix.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/typecheck.h>

#include "expr2smv.h"
#include "smv_expr.h"
#include "smv_index.h"
#include "smv_range.h"
#include "smv_types.h"

#include <algorithm>
#include <cassert>
#include <set>
#include <stack>
#include <unordered_set>

// Modelled in Lean: lean/smv_frontend/SmvFrontend/Impl/Typecheck.lean,
// which maps each function below to its Lean counterpart and marks the
// deliberate differences (lean/smv_frontend/README.md).

class smv_typecheckt:public typecheckt
{
public:
  smv_typecheckt(
    smv_parse_treet &_smv_parse_tree,
    symbol_table_baset &_symbol_table,
    const std::string &_module_identifier,
    message_handlert &_message_handler)
    : typecheckt(_message_handler),
      smv_parse_tree(_smv_parse_tree),
      symbol_table(_symbol_table),
      module_identifier(_module_identifier)
  {
    nondet_count=0;
  }

  ~smv_typecheckt() override
  {
  }

  typedef enum
  {
    INIT,
    INVAR,
    TRANS,
    OTHER,
    LTL,
    CTL
  } modet;

  void convert(smv_parse_treet::modulet &);

  void create_var_symbols(const smv_parse_treet::modulet::element_listt &);

  void convert(exprt &);

  void typecheck(exprt &, modet);
  void typecheck_op(exprt &, const typet &, modet);

  void typecheck() override;

  // These output SMV syntax
  std::string to_string(const typet &) const;
  std::string to_string(const exprt &) const;

protected:
  smv_parse_treet &smv_parse_tree;
  symbol_table_baset &symbol_table;
  smv_indext index;
  const std::string &module_identifier;

  // names declared as variables, definitions or parameters in the module
  // currently being converted
  std::unordered_set<irep_idt, irep_id_hash> local_names;

  static void
  check_duplicate_module_names(const smv_parse_treet::module_listt &);
  void check_enum_name_collisions() const;
  void check_type(typet &);
  smv_ranget convert_type(const typet &) const;

  void variable_checks(const smv_parse_treet::modulet &) const;
  bool uses_next(const exprt &expr) const;
  void no_next_allowed(const exprt &expr) const;
  void no_LTL_allowed(const exprt &expr) const;
  void no_CTL_allowed(const exprt &expr) const;

  void convert(smv_parse_treet::modulet::elementt &);
  void typecheck(smv_parse_treet::modulet::elementt &);
  void typecheck_expr_node(exprt &, modet);
  void process_smv_next_rec(exprt &expr, bool next);
  void convert_expr_to(exprt &, const typet &dest) const;
  void typecheck_assignment(exprt &);
  exprt set_to_predicate(
    const exprt &element,
    const exprt &set_expression,
    const source_locationt &) const;
  exprt convert_word_constant(const constant_exprt &) const;

  void assignment_lhs_checks(
    const exprt &lhs,
    smv_parse_treet::modulet::elementt::element_typet);

  smv_parse_treet::modulet *modulep;

  unsigned nondet_count;

  void flatten_hierarchy(smv_parse_treet::modulet &);

  void instantiate(
    smv_parse_treet::modulet &,
    const irep_idt &module_base_name,
    const irep_idt &instance,
    const exprt::operandst &arguments,
    const source_locationt &);

  typet type_union(
    const typet &type1,
    const typet &type2,
    const source_locationt &) const;

  // a variant of type union that allows set types
  typet
  set_type_union(const std::vector<typet> &, const source_locationt &) const;

  typedef std::map<irep_idt, exprt> rename_mapt;

  void convert_ports(smv_parse_treet::modulet &, typet &dest);

  // for defines
  class definet
  {
  public:
    exprt value;
    bool typechecked = false, in_progress = false, uses_next = false;

    explicit definet(const exprt &_v) : value(_v)
    {
    }

    definet()
    {
    }
  };

  typedef std::unordered_map<irep_idt, definet, irep_id_hash> define_mapt;
  define_mapt define_map;

  void collect_define(const exprt &lhs, const exprt &rhs);
  void typecheck_defines();
  void typecheck_define(define_mapt::iterator);
  std::vector<define_mapt::iterator> unfinished_defines_used(const exprt &);
  void convert_defines(exprt::operandst &invar);

  // for variables
  class vart
  {
  public:
    bool assigned_next = false, assigned_init = false, assigned_current = false;
  };

  using var_mapt = std::unordered_map<irep_idt, vart, irep_id_hash>;
  var_mapt var_map;

  static irep_idt strip_smv_prefix(irep_idt id)
  {
    if(id.starts_with("smv::"))
      return std::string(id2string(id), 5, std::string::npos);
    else
      return id;
  }

  mp_integer require_integer_constant(const exprt &) const;
  std::optional<mp_integer> integer_constant_value(const exprt &) const;

  void lower_node(exprt &) const;

  void lower(typet &) const;

  void lower(exprt &expr) const
  {
    expr.visit_post([this](exprt &expr) { lower_node(expr); });
  }
};

/*******************************************************************\

Function: merge_complex_identifier

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

irep_idt merge_complex_identifier(const exprt &expr)
{
  if(expr.id() == ID_smv_identifier)
    return to_smv_identifier_expr(expr).identifier();
  else if(expr.id() == ID_member)
  {
    auto &member_expr = to_member_expr(expr);
    return id2string(merge_complex_identifier(member_expr.compound())) + '.' +
           id2string(member_expr.get_component_name());
  }
  else if(expr.id() == ID_index)
  {
    auto &index_expr = to_index_expr(expr);
    auto &index = index_expr.index();
    PRECONDITION(index.is_constant());
    auto index_string = id2string(to_constant_expr(index).get_value());
    return id2string(merge_complex_identifier(index_expr.array())) + '.' +
           index_string;
  }
  else
  {
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      false, "unexpected complex_identifier", expr.pretty());
  }
}

/*******************************************************************\

Function: declared_base_name

  Inputs:

 Outputs:

 Purpose: the name declared by a variable or definition, before or
          after conversion

\*******************************************************************/

static irep_idt declared_base_name(const exprt &expr)
{
  if(expr.id() == ID_symbol)
  {
    const std::string &identifier =
      id2string(to_symbol_expr(expr).identifier());
    const std::string separator = "::var::";
    auto pos = identifier.rfind(separator);
    if(pos == std::string::npos)
      return identifier;
    return identifier.substr(pos + separator.size());
  }

  return merge_complex_identifier(expr);
}

/*******************************************************************\

Function: smv_typecheckt::convert_ports

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::convert_ports(
  smv_parse_treet::modulet &smv_module,
  typet &dest)
{
  irept::subt &ports=dest.add(ID_ports).get_sub();

  ports.reserve(smv_module.parameters.size());

  for(const auto &port_name : smv_module.parameters)
  {
    ports.push_back(exprt(ID_symbol));
    ports.back().set(
      ID_identifier,
      id2string(smv_module.identifier) + "::var::" + id2string(port_name));
  }
}

/*******************************************************************\

Function: smv_typecheckt::flatten_hierarchy

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::flatten_hierarchy(smv_parse_treet::modulet &smv_module)
{
  // Not using ranged for since we will append to the list we are
  // iterating over! This avoids recursion.
  for(auto element_it = smv_module.elements.begin();
      element_it != smv_module.elements.end();
      ++element_it)
  {
    auto &element = *element_it;

    if(element.is_var() && element.expr.type().id() == ID_smv_module_instance)
    {
      auto &instance = to_smv_module_instance_type(element.expr.type());

      for(auto &argument : instance.arguments())
        convert(argument);

      // the base name of the instance, not the module
      auto instance_base_name =
        to_smv_identifier_expr(element.expr).identifier();

      instantiate(
        smv_module,
        instance.base_name(),
        instance_base_name,
        instance.arguments(),
        instance.source_location());
    }

    if(
      element.is_var() &&
      element.expr.type().id() == ID_smv_process_module_instance)
    {
      throw errort().with_location(element.expr.source_location())
        << "no support for asynchronous processes";
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::instantiate

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::instantiate(
  smv_parse_treet::modulet &smv_module,
  const irep_idt &module_base_name,
  const irep_idt &instance,
  const exprt::operandst &arguments,
  const source_locationt &location)
{
  // Find the module
  auto module_it = index.module_map.find(module_base_name);

  if(module_it == index.module_map.end())
  {
    throw errort().with_location(location)
      << "submodule `" << module_base_name << "' not found";
  }

  const auto &instantiated_module = *module_it->second;
  const auto &parameters = instantiated_module.parameters;

  // map the arguments to parameters
  if(parameters.size() != arguments.size())
  {
    throw errort().with_location(location)
      << "submodule `" << module_base_name << "' has wrong number of arguments";
  }

  rename_mapt parameter_map;

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    parameter_map.emplace(parameters[i], arguments[i]);
  }

  // Names declared in the instantiated module shadow global enum
  // constants with the same spelling.
  std::unordered_set<irep_idt, irep_id_hash> instantiated_local_names;

  for(const auto &parameter : parameters)
    instantiated_local_names.insert(parameter);

  for(const auto &element : instantiated_module.elements)
  {
    if(element.is_var() || element.is_ivar())
      instantiated_local_names.insert(merge_complex_identifier(element.expr));
    else if(element.is_define())
      instantiated_local_names.insert(merge_complex_identifier(element.lhs()));
  }

  // We add a prefix to all identifiers in the instantiated
  // module -- this prefix is called "context" in Sec. 2.3.16 in
  // the NuSMV 2.7 manual.
  const std::string context = id2string(instance) + '.';

  // copy the parse tree elements
  for(auto &src_element : instantiated_module.elements)
  {
    auto copy = src_element;

    // replace the parameter identifiers,
    // and add the context prefix to non-parameter, non-enum identifiers
    auto rename =
      [&parameter_map, &context, &instantiated_local_names, this](exprt &expr)
    {
      if(expr.id() == ID_smv_identifier)
      {
        auto identifier = to_smv_identifier_expr(expr).identifier();
        auto parameter_it = parameter_map.find(identifier);
        if(parameter_it != parameter_map.end())
        {
          // It's a parameter
          expr = parameter_it->second;
        }
        else if(
          instantiated_local_names.find(identifier) ==
            instantiated_local_names.end() &&
          index.enum_names.find(identifier) != index.enum_names.end())
        {
          // It's a global enum constant, leave as is
        }
        else
        {
          // add the context prefix
          to_smv_identifier_expr(expr).identifier(
            context + id2string(identifier));
        }
      }
    };

    copy.expr.visit_post(rename);

    // The arguments of a module instance are in the scope of the module
    // that is being instantiated, and are renamed in the same way.
    if(copy.is_var() && copy.expr.type().id() == ID_smv_module_instance)
    {
      for(auto &argument :
          to_smv_module_instance_type(copy.expr.type()).arguments())
        argument.visit_post(rename);
    }

    // add to main parse tree
    smv_module.elements.push_back(copy);
  }
}

/*******************************************************************\

Function: smv_typecheckt::require_integer_constant

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

mp_integer smv_typecheckt::require_integer_constant(const exprt &expr) const
{
  if(expr.id() != ID_constant)
  {
    throw errort().with_location(expr.source_location())
      << "expected constant expression";
  }

  if(expr.type().id() != ID_integer && expr.type().id() != ID_range)
  {
    throw errort().with_location(expr.source_location())
      << "expected integer expression";
  }

  return numeric_cast_v<mp_integer>(to_constant_expr(expr));
}

/*******************************************************************\

Function: smv_typecheckt::check_type

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::check_type(typet &type)
{
  if(type.id() == ID_smv_array)
  {
    auto &array_type = to_smv_array_type(type);

    auto from = require_integer_constant(array_type.from());
    auto to = require_integer_constant(array_type.to());

    if(to < from)
      throw errort().with_location(type.source_location())
        << "array must end with number >= `" << from << '\'';

    // The index of an array element is not adjusted by the offset.
    if(from != 0)
      throw errort().with_location(type.source_location())
        << "no support for arrays that do not start at 0";

    // recursive call
    check_type(array_type.element_type());

    // The size is an expression, not an attribute; otherwise the array is
    // taken to be unbounded.
    auto source_location = type.source_location();
    typet element_type = array_type.element_type();
    type = array_typet{
      std::move(element_type), from_integer(to - from + 1, integer_typet{})};
    type.add_source_location() = std::move(source_location);
  }
  else if(type.id() == ID_smv_enumeration)
  {
    // normalize the ordering of elements
    to_smv_enumeration_type(type).normalize();
  }
  else if(type.id() == ID_smv_range)
  {
    auto &range_type = to_smv_range_type(type);

    auto from = require_integer_constant(range_type.from());
    auto to = require_integer_constant(range_type.to());

    if(from > to)
      throw errort().with_location(type.source_location()) << "range is empty";

    type.id(ID_range);
    type.set(ID_from, integer2string(from));
    type.set(ID_to, integer2string(to));
  }
  else if(type.id() == ID_smv_signed_word)
  {
    auto &word_type = to_smv_signed_word_type(type);

    auto width = require_integer_constant(word_type.width());

    if(width < 1)
      throw errort().with_location(type.source_location())
        << "word width must be 1 or larger";

    type.id(ID_signedbv);
    type.set(ID_width, integer2string(width));
  }
  else if(type.id() == ID_smv_word || type.id() == ID_smv_unsigned_word)
  {
    auto &word_type = to_smv_word_base_type(type);

    auto width = require_integer_constant(word_type.width());

    if(width < 1)
      throw errort().with_location(type.source_location())
        << "word width must be 1 or larger";

    type.id(ID_unsignedbv);
    type.set(ID_width, integer2string(width));
  }
}

/*******************************************************************\

Function: smv_typecheckt::convert_type

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

smv_ranget smv_typecheckt::convert_type(const typet &src) const
{
  if(src.id()==ID_bool)
  {
    return {0, 1};
  }
  else if(src.id()==ID_range)
  {
    return smv_ranget::from_type(to_integer_range_type(src));
  }
  else if(src.id() == ID_smv_enumeration)
  {
    smv_ranget dest;

    dest.from=0;

    std::size_t number_of_elements =
      to_smv_enumeration_type(src).elements().size();

    if(number_of_elements==0)
      dest.to=0;
    else
      dest.to=(long long)number_of_elements-1;

    return dest;
  }
  else
  {
    throw errort().with_location(src.source_location())
      << "Unexpected type: `" << to_string(src) << "'";
  }
}

/*******************************************************************\

Function: smv_typecheckt::type_union

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

typet smv_typecheckt::type_union(
  const typet &type1,
  const typet &type2,
  const source_locationt &source_location) const
{
  if(type1.id() == ID_smv_set || type2.id() == ID_smv_set)
  {
    throw errort().with_location(source_location)
      << "set types not allowed here";
  }

  if(type1==type2) return type1;

  if(type1.is_nil())
    return type2;

  if(type2.is_nil())
    return type1;

  if(
    type1.id() == ID_signedbv || type1.id() == ID_unsignedbv ||
    type2.id() == ID_signedbv || type2.id() == ID_unsignedbv)
  {
    throw errort().with_location(source_location)
      << "no type union for types " << to_string(type1) << " and "
      << to_string(type2);
  }

  // both enums?
  if(type1.id() == ID_smv_enumeration && type2.id() == ID_smv_enumeration)
  {
    auto &e_type1 = to_smv_enumeration_type(type1);
    auto &e_type2 = to_smv_enumeration_type(type2);

    return ::type_union(e_type1, e_type2);
  }

  // one of them enum?
  if(type1.id() == ID_smv_enumeration || type2.id() == ID_smv_enumeration)
  {
    throw errort().with_location(source_location)
      << "no type union for types " << to_string(type1) << " and "
      << to_string(type2);
  }

  smv_ranget range1=convert_type(type1);
  smv_ranget range2=convert_type(type2);

  range1.make_union(range2);

  if((type1.id()==ID_bool || type2.id()==ID_bool) &&
     range1.is_bool())
  {
    return bool_typet();
  }
  else
  {
    return range1.to_type();
  }
}

/*******************************************************************\

Function: smv_typecheckt::set_type_union

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

typet smv_typecheckt::set_type_union(
  const std::vector<typet> &types,
  const source_locationt &source_location) const
{
  PRECONDITION(!types.empty());

  typet union_type;
  bool first = true;
  bool have_set = false;

  for(auto &type : types)
  {
    // decay sets to their element type
    typet type_decayed;

    if(type.id() == ID_smv_set)
    {
      type_decayed = to_smv_set_type(type).element_type();
      have_set = true;
    }
    else
      type_decayed = type;

    if(first)
    {
      union_type = type_decayed;
      first = false;
    }
    else
    {
      union_type = type_union(union_type, type_decayed, source_location);
    }
  }

  if(have_set)
    return smv_set_typet{union_type};
  else
    return union_type;
}

/*******************************************************************\

Function: smv_typecheckt::typecheck

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck(exprt &expr, modet mode)
{
  expr.visit_post([mode, this](exprt &node)
                  { typecheck_expr_node(node, mode); });

  process_smv_next_rec(expr, false);
}

/*******************************************************************\

Function: convert_word_constant

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt smv_typecheckt::convert_word_constant(
  const constant_exprt &src_expr) const
{
  auto &src = id2string(src_expr.get_value());

  DATA_INVARIANT(src[0] == '0', "word constant grammar");

  std::size_t index = 1;
  bool is_signed = false;

  DATA_INVARIANT(index < src.size(), "word constant length");

  switch(src[index])
  {
  case 's':
  case 'S':
    is_signed = true;
    index++;
    break;

  case 'u':
  case 'U':
    // this is the default
    index++;
    break;

  default:;
  }

  DATA_INVARIANT(index < src.size(), "word constant length");

  unsigned base;
  switch(src[index])
  {
  case 'd':
  case 'D':
    base = 10;
    break;

  case 'h':
  case 'H':
    base = 16;
    break;

  case 'b':
  case 'B':
    base = 2;
    break;

  case 'o':
  case 'O':
    base = 8;
    break;

  default:
    DATA_INVARIANT(false, "word constant base");
  }

  index++;

  DATA_INVARIANT(index < src.size(), "word constant length");

  std::optional<mp_integer> bits = {};

  // optional number of bits
  if(isdigit(src[index]))
  {
    std::string bits_str;
    for(; index < src.size() && isdigit(src[index]); index++)
    {
      bits_str += src[index];
    }

    bits = string2integer(bits_str);
  }

  std::string digits;
  digits.reserve(src.size());

  for(; index < src.size(); index++)
  {
    const char ch = src[index];

    if(ch == '_')
      continue;

    // The scanner permits the characters '0'-'9', 'a'-'f' and 'A'-'F'
    // for every base. Reject the digits that are invalid for this base
    // instead of silently computing a wrong value.
    unsigned digit;
    if(ch >= '0' && ch <= '9')
      digit = ch - '0';
    else if(ch >= 'a' && ch <= 'f')
      digit = ch - 'a' + 10;
    else if(ch >= 'A' && ch <= 'F')
      digit = ch - 'A' + 10;
    else
    {
      throw errort{}.with_location(src_expr.source_location())
        << "invalid digit in word constant";
    }

    if(digit >= base)
      throw errort{}.with_location(src_expr.source_location())
        << "invalid digit in word constant";

    digits.push_back(ch);
  }

  if(!bits.has_value())
  {
    if(base == 10)
      throw errort{}.with_location(src_expr.source_location())
        << "decimal word constant without width";
    else if(base == 2)
      bits = digits.size();
    else if(base == 8)
      bits = digits.size() * 3;
    else if(base == 16)
      bits = digits.size() * 4;
  }

  auto digits_int = string2integer(digits, base);

  // Check that the value fits into the width of the constant.
  // Following the NuSMV manual, section "Word Constant", the value of a
  // word constant has to be in the range 0..2^width-1. Signed decimal
  // word constants are further restricted to 0..2^(width-1); signed
  // constants with a non-decimal base may use the full bit pattern.
  if(bits.value() >= 1)
  {
    if(digits_int >= power(mp_integer{2}, bits.value()))
      throw errort{}.with_location(src_expr.source_location())
        << "word constant value is outside of its width";

    if(
      is_signed && base == 10 &&
      digits_int > power(mp_integer{2}, bits.value() - 1))
      throw errort{}.with_location(src_expr.source_location())
        << "word constant value is outside of its width";
  }

  auto type =
    bitvector_typet{is_signed ? ID_signedbv : ID_unsignedbv, bits.value()};

  return from_integer(digits_int, type).with_source_location(src_expr);
}

/*******************************************************************\

Function: smv_typecheckt::process_smv_next_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::process_smv_next_rec(exprt &expr, bool next)
{
  // pre-traversal
  if(expr.id() == ID_smv_next)
  {
    if(next)
    {
      throw errort().with_location(expr.find_source_location())
        << "next(next(...)) encountered";
    }

    expr = to_smv_next_expr(expr).op();

    process_smv_next_rec(expr, true);
    return;
  }

  // typecheck all the operands recursively
  for(auto &op : expr.operands())
    process_smv_next_rec(op, next);

  // now post-traversal
  if(expr.id() == ID_symbol)
  {
    const irep_idt &identifier = expr.get(ID_identifier);

    auto define_it = define_map.find(identifier);
    if(define_it != define_map.end())
      DATA_INVARIANT(
        define_it->second.typechecked,
        "defines used must be typechecked already");

    auto s_it=symbol_table.get_writeable(identifier);

    if(s_it==nullptr)
    {
      throw errort().with_location(expr.find_source_location())
        << "variable `" << identifier << "' not found";
    }

    if(next)
    {
      expr.id(ID_next_symbol);
      symbolt &symbol = *s_it;

      if(symbol.module == module_identifier)
      {
        symbol.is_input = false;
        symbol.is_state_var = true;
      }
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::integer_constant_value

  Inputs:

 Outputs:

 Purpose: The value of an integer expression built from constants
          and defines, e.g., `0 - 1`, or none.

\*******************************************************************/

std::optional<mp_integer>
smv_typecheckt::integer_constant_value(const exprt &expr) const
{
  exprt tmp = expr;

  // Expand the defines, which are typechecked before they are used.
  // The iterator then visits the expanded values.
  for(auto it = tmp.depth_begin(), end = tmp.depth_end(); it != end; ++it)
  {
    if(it->id() == ID_symbol)
    {
      auto define_it = define_map.find(to_symbol_expr(*it).identifier());
      if(define_it != define_map.end() && define_it->second.typechecked)
        it.mutate() = define_it->second.value;
    }
  }

  // The simplifier does not fold arithmetic on range types.
  for(auto it = tmp.depth_begin(), end = tmp.depth_end(); it != end; ++it)
  {
    if(it->type().id() == ID_range)
      it.mutate().type() = integer_typet{};
  }

  const namespacet ns{symbol_table};
  return numeric_cast<mp_integer>(simplify_expr(tmp, ns));
}

/*******************************************************************\

Function: smv_typecheckt::typecheck_expr_node

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck_expr_node(exprt &expr, modet mode)
{
  // now post-traversal
  if(expr.id() == ID_symbol)
  {
    const irep_idt &identifier = to_symbol_expr(expr).identifier();

    auto define_it = define_map.find(identifier);
    if(define_it != define_map.end())
      DATA_INVARIANT(
        define_it->second.typechecked,
        "defines used must be typechecked already");

    auto s_it = symbol_table.get_writeable(identifier);

    if(s_it == nullptr)
    {
      throw errort().with_location(expr.find_source_location())
        << "variable `" << identifier << "' not found";
    }

    symbolt &symbol=*s_it;

    assert(symbol.type.is_not_nil());
    expr.type()=symbol.type;

    if(mode == INIT)
    {
      if(symbol.module == module_identifier)
      {
        symbol.is_input=false;
        symbol.is_state_var=true;
      }
    }
  }
  else if(expr.id() == ID_smv_next)
  {
    // handled by process_smv_next
    expr.type() = to_smv_next_expr(expr).op().type();
  }
  else if(expr.id() == ID_next_symbol)
  {
    // should not have been generated yet
    PRECONDITION(false);
  }
  else if(
    expr.id() == ID_and || expr.id() == ID_or || expr.id() == ID_xor ||
    expr.id() == ID_xnor || expr.id() == ID_not || expr.id() == ID_implies)
  {
    PRECONDITION(!expr.operands().empty());

    auto &op0_type = to_multi_ary_expr(expr).op0().type();

    // boolean or bit-wise?
    if(op0_type.id() == ID_signedbv || op0_type.id() == ID_unsignedbv)
    {
      auto new_id = irep_idt();

      if(expr.id() == ID_and)
        new_id = ID_bitand;
      else if(expr.id() == ID_or)
        new_id = ID_bitor;
      else if(expr.id() == ID_xor)
        new_id = ID_bitxor;
      else if(expr.id() == ID_xnor)
        new_id = ID_bitxnor;
      else if(expr.id() == ID_not)
        new_id = ID_bitnot;
      else if(expr.id() == ID_implies)
        new_id = ID_smv_bitimplies;
      else
        new_id = expr.id();

      expr.id(new_id);

      expr.type() = op0_type;
    }
    else
    {
      expr.type() = bool_typet{};
    }

    for(auto &op : expr.operands())
      convert_expr_to(op, expr.type());
  }
  else if(expr.id() == ID_smv_iff)
  {
    auto &binary_expr = to_binary_expr(expr);

    auto &op0_type = binary_expr.op0().type();

    if(op0_type.id() == ID_signedbv || op0_type.id() == ID_unsignedbv)
    {
      expr.set(ID_C_smv_iff, true);
      expr.id(ID_bitxnor);
      convert_expr_to(binary_expr.rhs(), op0_type);
      expr.type() = op0_type;
    }
    else
    {
      expr.type() = bool_typet{};
      convert_expr_to(binary_expr.lhs(), expr.type());
      convert_expr_to(binary_expr.rhs(), expr.type());
      expr.set(ID_C_smv_iff, true);
      expr.id(ID_equal);
    }
  }
  else if(expr.id()==ID_constraint_select_one)
  {
    typet op_type;
    op_type.make_nil();

    for(const auto &op : expr.operands())
    {
      typet tmp = type_union(op.type(), op_type, expr.source_location());
      op_type=tmp;
    }

    for(auto &op : expr.operands())
      convert_expr_to(op, op_type);

    expr.type()=op_type;
  }
  else if(expr.id()==ID_equal || expr.id()==ID_notequal ||
          expr.id()==ID_lt || expr.id()==ID_le ||
          expr.id()==ID_gt || expr.id()==ID_ge)
  {
    expr.type() = bool_typet{};

    exprt &op0 = to_binary_expr(expr).op0();
    exprt &op1 = to_binary_expr(expr).op1();

    typet op_type = type_union(op0.type(), op1.type(), expr.source_location());

    // no set types
    if(op_type.id() == ID_smv_set)
      throw errort{}.with_location(expr.source_location())
        << "operator " << expr.id() << " does not allow set types";

    convert_expr_to(op0, op_type);
    convert_expr_to(op1, op_type);

    INVARIANT(op0.type() == op1.type(), "type of operands of relational operators");

    if(expr.id()==ID_lt || expr.id()==ID_le ||
       expr.id()==ID_gt || expr.id()==ID_ge)
    {
      if(
        op0.type().id() != ID_range && op0.type().id() != ID_signedbv &&
        op0.type().id() != ID_unsignedbv)
      {
        throw errort().with_location(expr.find_source_location())
          << "Expected number type for " << to_string(expr);
      }
    }
  }
  else if(expr.id() == ID_if) // ?:
  {
    auto &if_expr = to_if_expr(expr);
    auto &true_case = if_expr.true_case();
    auto &false_case = if_expr.false_case();

    convert_expr_to(if_expr.cond(), bool_typet{});

    // ?: supports sets
    expr.type() = set_type_union(
      {true_case.type(), false_case.type()}, expr.source_location());

    convert_expr_to(true_case, expr.type());
    convert_expr_to(false_case, expr.type());
  }
  else if(expr.id()==ID_plus || expr.id()==ID_minus ||
          expr.id()==ID_mult || expr.id()==ID_div ||
          expr.id()==ID_mod)
  {
    auto &op0 = to_binary_expr(expr).op0();
    auto &op1 = to_binary_expr(expr).op1();

    if(op0.type().id() == ID_range || op0.type().id() == ID_bool)
    {
      // find proper type for precise arithmetic
      smv_ranget new_range;

      smv_ranget smv_range0 = convert_type(op0.type());
      smv_ranget smv_range1 = convert_type(op1.type());

      if(expr.id() == ID_plus)
        new_range = smv_range0 + smv_range1;
      else if(expr.id() == ID_minus)
        new_range = smv_range0 - smv_range1;
      else if(expr.id() == ID_mult)
        new_range = smv_range0 * smv_range1;
      else if(expr.id() == ID_div)
      {
        throw errort().with_location(expr.source_location())
          << "no support for / on integer operands";
      }
      else if(expr.id() == ID_mod)
      {
        throw errort().with_location(expr.source_location())
          << "no support for % on integer operands";
      }
      else
        assert(false);

      auto location = expr.source_location();
      auto final_type = type_union(
        new_range.to_type(),
        type_union(op0.type(), op1.type(), location),
        location);
      expr.type() = final_type;

      convert_expr_to(op0, final_type);
      convert_expr_to(op1, final_type);
    }
    else if(op0.type().id() == ID_signedbv || op0.type().id() == ID_unsignedbv)
    {
      expr.type() = op0.type();
      convert_expr_to(op1, op0.type());
    }
    else
    {
      throw errort().with_location(expr.source_location())
        << "arithmetic operator requires integer or word type operands";
    }
  }
  else if(expr.id()==ID_constant)
  {
    const auto value = to_constant_expr(expr).get_value();
    auto &type = expr.type();

    if(type.id() == ID_integer)
    {
      mp_integer int_value = string2integer(id2string(value));
      expr.type() = integer_range_typet{int_value, int_value};
    }
    else if(type.id() == ID_smv_enumeration)
    {
      auto t = smv_enumeration_typet{{value}};
      expr.type() = std::move(t);
    }
    else if(type.id() == ID_bool)
    {
      // good as is
    }
    else if(type.id() == ID_smv_word_constant)
    {
      // turn into signedbv/unsignedbv
      expr = convert_word_constant(to_constant_expr(expr));
    }
    else
    {
      PRECONDITION(false);
    }
  }
  else if(expr.id() == ID_case)
  {
    // not typed, operand of smv_cases
  }
  else if(expr.id() == ID_smv_cases)
  {
    // case ... esac
    auto &cases_expr = to_smv_cases_expr(expr);

    if(cases_expr.cases().empty())
    {
      throw errort().with_location(cases_expr.source_location())
        << "Expected at least one case for cases expression";
    }

    // determine the result type
    std::vector<typet> operand_types;

    for(auto &case_expr : cases_expr.cases())
      operand_types.push_back(case_expr.value().type());

    // smv_cases allows sets
    cases_expr.type() = set_type_union(operand_types, expr.source_location());

    // go again, re-type the operands
    for(auto &case_expr : cases_expr.cases())
    {
      convert_expr_to(case_expr.condition(), bool_typet{});
      convert_expr_to(case_expr.value(), cases_expr.type());
    }
  }
  else if(
    expr.id() == ID_AG || expr.id() == ID_AX || expr.id() == ID_AF ||
    expr.id() == ID_EG || expr.id() == ID_EX || expr.id() == ID_EF)
  {
    expr.type() = bool_typet();
    auto &op = to_unary_expr(expr).op();
    convert_expr_to(op, expr.type());
  }
  else if(
    expr.id() == ID_smv_EBF || expr.id() == ID_smv_ABF ||
    expr.id() == ID_smv_EBG || expr.id() == ID_smv_ABG)
  {
    expr.type() = bool_typet();
    auto &op2 = to_ternary_expr(expr).op2();
    convert_expr_to(op2, expr.type());
  }
  else if(expr.id() == ID_smv_ABU || expr.id() == ID_smv_EBU)
  {
    expr.type() = bool_typet();
    for(std::size_t i = 0; i < expr.operands().size(); i++)
    {
      if(i == 0 || i == 3)
        convert_expr_to(expr.operands()[i], expr.type());
    }
  }
  else if(
    expr.id() == ID_X || expr.id() == ID_F || expr.id() == ID_G ||
    expr.id() == ID_smv_H || expr.id() == ID_smv_O || expr.id() == ID_smv_Y ||
    expr.id() == ID_smv_Z)
  {
    expr.type() = bool_typet{};
    auto &op = to_unary_expr(expr).op();
    convert_expr_to(op, expr.type());
  }
  else if(
    expr.id() == ID_EU || expr.id() == ID_ER || expr.id() == ID_AU ||
    expr.id() == ID_AR)
  {
    auto &binary_expr = to_binary_expr(expr);
    expr.type() = bool_typet{};
    convert_expr_to(binary_expr.lhs(), expr.type());
    convert_expr_to(binary_expr.rhs(), expr.type());
  }
  else if(
    expr.id() == ID_U || expr.id() == ID_R || expr.id() == ID_smv_S ||
    expr.id() == ID_smv_T)
  {
    auto &binary_expr = to_binary_expr(expr);
    expr.type() = bool_typet{};
    convert_expr_to(binary_expr.lhs(), expr.type());
    convert_expr_to(binary_expr.rhs(), expr.type());
  }
  else if(expr.id() == ID_index)
  {
    auto &index_expr = to_index_expr(expr);

    if(index_expr.array().type().id() != ID_array)
    {
      throw errort().with_location(expr.source_location())
        << "Operand to index select operator must be an array, but got "
        << to_string(index_expr.array().type());
    }

    auto &array_type = to_array_type(index_expr.array().type());
    auto &index = index_expr.index();

    // The index must be an integer or a word, as in NuSMV (Boolean and
    // enumeration indices are not supported).
    if(
      index.type().id() != ID_range && index.type().id() != ID_integer &&
      index.type().id() != ID_natural && index.type().id() != ID_signedbv &&
      index.type().id() != ID_unsignedbv)
    {
      throw errort().with_location(index.source_location())
        << "array index must be an integer";
    }

    // If the range of the index is entirely outside the bounds of the
    // array, reject it. Arrays start at 0 (see check_type).
    auto size_opt = numeric_cast<mp_integer>(array_type.size());
    if(index.type().id() == ID_range && size_opt.has_value())
    {
      auto &index_range = to_integer_range_type(index.type());

      if(index_range.to() < 0 || index_range.from() >= *size_opt)
      {
        throw errort().with_location(index.source_location())
          << "array index out of bounds";
      }

      // A constant expression such as `0 - 1` has a range type that may
      // overlap the bounds; reject it if its value is outside, as NuSMV
      // does.
      auto index_value = integer_constant_value(index);

      if(
        index_value.has_value() &&
        (*index_value < 0 || *index_value >= *size_opt))
      {
        throw errort().with_location(index.source_location())
          << "array index out of bounds";
      }

      // The solver back-ends enumerate the indices 0..size-1 of the array
      // in the type of the index, so it must contain them.
      mp_integer from = std::min(index_range.from(), mp_integer{0});
      mp_integer to = std::max(index_range.to(), *size_opt - 1);

      if(from != index_range.from() || to != index_range.to())
        convert_expr_to(index, integer_range_typet{from, to});
    }

    index_expr.type() = array_type.element_type();
  }
  else if(expr.id()==ID_typecast)
  {
    // only get added by type checker
    PRECONDITION(false);
  }
  else if(expr.id() == ID_smv_setin)
  {
    expr.type() = bool_typet{};
  }
  else if(expr.id() == ID_unary_minus)
  {
    auto &uminus_expr = to_unary_minus_expr(expr);
    auto &op_type = uminus_expr.op().type();

    if(op_type.id() == ID_range)
    {
      uminus_expr.type() =
        (-smv_ranget::from_type(to_integer_range_type(op_type))).to_type();
    }
    else if(op_type.id() == ID_signedbv || op_type.id() == ID_unsignedbv)
    {
      uminus_expr.type() = op_type;
    }
    else
    {
      throw errort().with_location(expr.source_location())
        << "Operand to unary minus must be integer or word type, but got "
        << to_string(op_type);
    }

    // constant folding
    if(uminus_expr.op().is_constant())
      expr = from_integer(
        -numeric_cast_v<mp_integer>(to_constant_expr(uminus_expr.op())),
        uminus_expr.type());
  }
  else if(expr.id() == ID_smv_swconst)
  {
    auto &binary_expr = to_binary_expr(expr);
    auto &value = binary_expr.lhs();
    auto &width = binary_expr.rhs();

    if(value.type().id() != ID_range && value.type().id() != ID_natural)
      throw errort().with_location(value.source_location())
        << "swconst value must be an integer";

    if(!value.is_constant())
      throw errort().with_location(value.source_location())
        << "swconst argument must be constant";

    if(width.type().id() != ID_range && width.type().id() != ID_natural)
      throw errort().with_location(width.source_location())
        << "swconst width must be an integer";

    if(!width.is_constant())
      throw errort().with_location(width.source_location())
        << "swconst argument must be constant";

    auto bits = numeric_cast_v<mp_integer>(to_constant_expr(width));
    auto type = signedbv_typet{bits};
    auto value_int = numeric_cast_v<mp_integer>(to_constant_expr(value));
    expr = from_integer(value_int, type)
             .with_source_location(expr.source_location());
  }
  else if(expr.id() == ID_smv_uwconst)
  {
    auto &binary_expr = to_binary_expr(expr);
    auto &value = binary_expr.lhs();
    auto &width = binary_expr.rhs();

    if(value.type().id() != ID_range && value.type().id() != ID_natural)
      throw errort().with_location(value.source_location())
        << "uwconst value must be an integer";

    if(!value.is_constant())
      throw errort().with_location(value.source_location())
        << "uwconst argument must be constant";

    if(width.type().id() != ID_range && width.type().id() != ID_natural)
      throw errort().with_location(width.source_location())
        << "uwconst width must be an integer";

    if(!width.is_constant())
      throw errort().with_location(width.source_location())
        << "uwconst argument must be constant";

    auto bits = numeric_cast_v<mp_integer>(to_constant_expr(width));
    auto type = unsignedbv_typet{bits};
    auto value_int = numeric_cast_v<mp_integer>(to_constant_expr(value));
    expr = from_integer(value_int, type)
             .with_source_location(expr.source_location());
  }
  else if(expr.id() == ID_smv_abs)
  {
    auto &op = to_unary_expr(expr).op();
    if(op.type().id() == ID_range)
    {
      // ok
      auto &range_type = to_integer_range_type(op.type());
      auto from = range_type.from();
      auto to = range_type.to();
      mp_integer abs_from, abs_to;
      if(from >= 0)
      {
        abs_from = from;
        abs_to = to;
      }
      else if(to < 0)
      {
        abs_from = -to;
        abs_to = -from;
      }
      else
      {
        abs_from = 0;
        abs_to = std::max(-from, to);
      }
      expr.type() = integer_range_typet{abs_from, abs_to};
    }
    else
    {
      throw errort().with_location(expr.source_location())
        << "abs expects integer";
    }
  }
  else if(expr.id() == ID_smv_bit_selection) // word[high:low]
  {
    auto &op = to_ternary_expr(expr).op0();

    if(op.type().id() != ID_unsignedbv && op.type().id() != ID_signedbv)
    {
      throw errort().with_location(op.source_location())
        << "bit selection expects word";
    }

    auto &high = to_ternary_expr(expr).op1();

    // high must be an integer constant
    if(high.type().id() != ID_range && high.type().id() != ID_natural)
    {
      throw errort().with_location(expr.find_source_location())
        << "bit-select high must be integer, but got "
        << to_string(high.type());
    }

    if(high.id() != ID_constant)
      throw errort().with_location(expr.find_source_location())
        << "bit-select high must be constant";

    auto high_int = numeric_cast_v<mp_integer>(to_constant_expr(high));

    auto &low = to_ternary_expr(expr).op2();

    // low must be an integer constant
    if(low.type().id() != ID_range && low.type().id() != ID_natural)
    {
      throw errort().with_location(expr.find_source_location())
        << "bit-select low must be integer, but got " << to_string(low.type());
    }

    if(low.id() != ID_constant)
      throw errort().with_location(expr.find_source_location())
        << "bit-select low must be constant";

    auto low_int = numeric_cast_v<mp_integer>(to_constant_expr(low));

    if(low_int > high_int)
      throw errort().with_location(expr.find_source_location())
        << "bit-select high must not be smaller than low";

    // The bounds must fit the operand.
    mp_integer width = to_bitvector_type(op.type()).get_width();

    if(low_int < 0 || high_int >= width)
      throw errort().with_location(expr.find_source_location())
        << "bit-select out of range";

    auto result_width = numeric_cast_v<std::size_t>(high_int - low_int + 1);

    // always unsigned, even if op is signed
    expr.type() = unsignedbv_typet{result_width};
  }
  else if(expr.id() == ID_smv_bool)
  {
    auto &op = to_unary_expr(expr).op();

    if(
      op.type().id() == ID_bool || op.type().id() == ID_unsignedbv ||
      op.type().id() == ID_signedbv || op.type().id() == ID_range)
    {
      // ok
    }
    else
      throw errort().with_location(expr.source_location())
        << "bool expects boolean, integer or word";

    expr.type() = bool_typet{};
  }
  else if(expr.id() == ID_smv_count)
  {
    auto &multi_ary_expr = to_multi_ary_expr(expr);
    for(auto &op : multi_ary_expr.operands())
    {
      if(op.type().id() != ID_bool)
        throw errort().with_location(op.source_location())
          << "count expects boolean arguments";
    }
    expr.type() = integer_range_typet{0, multi_ary_expr.operands().size()};
  }
  else if(expr.id() == ID_smv_max || expr.id() == ID_smv_min)
  {
    auto &binary_expr = to_binary_expr(expr);

    binary_expr.type() = type_union(
      binary_expr.lhs().type(),
      binary_expr.rhs().type(),
      expr.source_location());

    if(binary_expr.type().id() == ID_range)
    {
      // ok
    }
    else
      throw errort().with_location(expr.source_location())
        << "min/max expect integers";

    convert_expr_to(binary_expr.lhs(), binary_expr.type());
    convert_expr_to(binary_expr.rhs(), binary_expr.type());
  }
  else if(expr.id() == ID_smv_toint)
  {
    auto &op = to_unary_expr(expr).op();

    if(op.type().id() == ID_bool)
    {
      expr.type() = integer_range_typet{0, 1};
    }
    else if(op.type().id() == ID_unsignedbv || op.type().id() == ID_signedbv)
    {
      auto &op_type = to_integer_bitvector_type(op.type());
      expr.type() = integer_range_typet{op_type.smallest(), op_type.largest()};
    }
    else if(op.type().id() == ID_range)
    {
      // leave as is
      expr.type() = op.type();
    }
    else
      throw errort().with_location(expr.source_location())
        << "toint expects boolean, integer or word";
  }
  else if(expr.id() == ID_smv_word1)
  {
    auto &op = to_unary_expr(expr).op();

    if(op.type().id() != ID_bool)
      throw errort().with_location(op.source_location())
        << "word1 expects boolean argument";

    expr.type() = unsignedbv_typet{1};
  }
  else if(
    expr.id() == ID_shr || expr.id() == ID_shl || expr.id() == ID_lshr ||
    expr.id() == ID_ashr)
  {
    auto &binary_expr = to_binary_expr(expr);

    // The LHS must be a word type.
    binary_expr.type() = binary_expr.lhs().type();

    if(binary_expr.type().id() == ID_signedbv)
    {
      if(expr.id() == ID_shr)
        expr.id(ID_ashr);
    }
    else if(binary_expr.type().id() == ID_unsignedbv)
    {
      if(expr.id() == ID_shr)
        expr.id(ID_lshr);
    }
    else
    {
      throw errort().with_location(expr.find_source_location())
        << "Shift operand must be word type";
    }

    // The RHS must be an integer constant
    if(
      binary_expr.rhs().type().id() != ID_range &&
      binary_expr.rhs().type().id() != ID_natural)
    {
      throw errort().with_location(expr.find_source_location())
        << "Shift distance must be integer, but got "
        << to_string(binary_expr.rhs().type());
    }

    if(binary_expr.rhs().id() != ID_constant)
      throw errort().with_location(expr.find_source_location())
        << "Shift distance must be constant";

    // distance must be 0...w, where w is the number of bits of the LHS
    auto distance =
      numeric_cast_v<mp_integer>(to_constant_expr(binary_expr.rhs()));

    if(distance < 0)
      throw errort().with_location(expr.find_source_location())
        << "Shift distance must not be negative";

    auto bits = to_bitvector_type(binary_expr.type()).get_width();

    if(distance > bits)
      throw errort().with_location(expr.find_source_location())
        << "Shift distance is too large";

    binary_expr.rhs() =
      from_integer(distance, natural_typet{})
        .with_source_location(binary_expr.rhs().source_location());
  }
  else if(expr.id() == ID_concatenation)
  {
    auto &binary_expr = to_binary_expr(expr);

    if(
      binary_expr.lhs().type().id() != ID_signedbv &&
      binary_expr.lhs().type().id() != ID_unsignedbv)
    {
      throw errort().with_location(expr.find_source_location())
        << "Concatenation operand must have word type";
    }

    if(
      binary_expr.rhs().type().id() != ID_signedbv &&
      binary_expr.rhs().type().id() != ID_unsignedbv)
    {
      throw errort().with_location(expr.find_source_location())
        << "Concatenation operand must have word type";
    }

    auto bits = to_bitvector_type(binary_expr.lhs().type()).get_width() +
                to_bitvector_type(binary_expr.rhs().type()).get_width();

    binary_expr.type() = unsignedbv_typet{bits};
  }
  else if(expr.id() == ID_smv_sizeof)
  {
    auto &op = to_unary_expr(expr).op();

    if(op.type().id() == ID_signedbv || op.type().id() == ID_unsignedbv)
    {
      auto bits = to_bitvector_type(op.type()).get_width();
      expr = from_integer(bits, integer_range_typet{bits, bits});
    }
    else
    {
      throw errort().with_location(expr.find_source_location())
        << "sizeof operand must have word type";
    }
  }
  else if(expr.id() == ID_smv_resize)
  {
    auto &binary_expr = to_binary_expr(expr);
    auto &lhs_type = binary_expr.lhs().type();
    auto &width = binary_expr.rhs();

    if(lhs_type.id() != ID_signedbv && lhs_type.id() != ID_unsignedbv)
      throw errort().with_location(binary_expr.lhs().source_location())
        << "resize operand must have word type";

    if(width.type().id() != ID_range && width.type().id() != ID_natural)
      throw errort().with_location(width.source_location())
        << "resize width must be an integer";

    if(!width.is_constant())
      throw errort().with_location(width.source_location())
        << "resize width must be constant";

    auto new_bits = numeric_cast_v<mp_integer>(to_constant_expr(width));

    if(new_bits < 1)
      throw errort().with_location(expr.find_source_location())
        << "resize width must be at least 1";

    if(lhs_type.id() == ID_signedbv)
      expr.type() = signedbv_typet{new_bits};
    else
      expr.type() = unsignedbv_typet{new_bits};
  }
  else if(expr.id() == ID_smv_extend)
  {
    auto &binary_expr = to_binary_expr(expr);
    auto &lhs_type = binary_expr.lhs().type();
    auto &width = binary_expr.rhs();

    if(lhs_type.id() != ID_signedbv && lhs_type.id() != ID_unsignedbv)
      throw errort().with_location(binary_expr.lhs().source_location())
        << "extend operand must have word type";

    if(width.type().id() != ID_range && width.type().id() != ID_natural)
      throw errort().with_location(width.source_location())
        << "extend width must be an integer";

    if(!width.is_constant())
      throw errort().with_location(width.source_location())
        << "extend width must be constant";

    auto old_bits = to_bitvector_type(lhs_type).get_width();
    auto extension = numeric_cast_v<mp_integer>(to_constant_expr(width));

    if(extension < 0)
      throw errort().with_location(expr.find_source_location())
        << "extend width must not be negative";

    auto new_bits = old_bits + extension;

    if(lhs_type.id() == ID_signedbv)
      expr.type() = signedbv_typet{new_bits};
    else
      expr.type() = unsignedbv_typet{new_bits};
  }
  else if(expr.id() == ID_smv_unsigned_cast)
  {
    // a reinterpret cast
    auto &op = to_smv_unsigned_cast_expr(expr).op();
    if(op.type().id() == ID_signedbv)
      expr.type() = unsignedbv_typet{to_signedbv_type(op.type()).get_width()};
    else
    {
      throw errort().with_location(expr.find_source_location())
        << "unsigned operand must have signed word type";
    }
  }
  else if(expr.id() == ID_smv_signed_cast)
  {
    // a reinterpret cast
    auto &op = to_smv_signed_cast_expr(expr).op();
    if(op.type().id() == ID_unsignedbv)
      expr.type() = signedbv_typet{to_unsignedbv_type(op.type()).get_width()};
    else
    {
      throw errort().with_location(expr.find_source_location())
        << "signed operand must have unsigned word type";
    }
  }
  else if(expr.id() == ID_smv_set || expr.id() == ID_smv_union)
  {
    // a set literal "{ ... }" or "a union b", which both mean the same
    std::vector<typet> types;
    types.reserve(expr.operands().size());

    for(auto &element : expr.operands())
      types.push_back(element.type());

    auto type = set_type_union(types, expr.source_location());

    // This is always a set
    if(type.id() != ID_smv_set)
      type = smv_set_typet{std::move(type)};

    auto &element_type = to_smv_set_type(type).element_type();

    if(element_type.id() == ID_signedbv || element_type.id() == ID_unsignedbv)
      throw errort{}.with_location(expr.source_location())
        << "sets of word-typed elements are not allowed";

    expr.type() = std::move(type);
  }
  else if(expr.id() == ID_smv_range)
  {
    // an integer set given as range "from .. to"
    auto &range_expr = to_smv_range_expr(expr);

    auto from = require_integer_constant(range_expr.from());
    auto to = require_integer_constant(range_expr.to());

    // NuSMV errors empty ranges
    if(from > to)
      throw errort().with_location(expr.source_location())
        << "empty ranges are not allowed";

    expr.type() = smv_set_typet{integer_range_typet{from, to}};
  }
  else
  {
    throw errort().with_location(expr.find_source_location())
      << "No type checking for " << expr.id();
  }
}

/*******************************************************************\

Function: smv_typecheckt::lower_node

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::lower_node(exprt &expr) const
{
  if(expr.id() == ID_smv_abs)
  {
    // turn into if
    auto &op = to_smv_abs_expr(expr).op();
    PRECONDITION(op.type().id() == ID_range);
    auto &range_type = to_integer_range_type(op.type());
    if(range_type.from() >= 0)
      expr = op; // no change
    else if(range_type.to() < 0)
    {
      // The operand type has no zero; use a range that includes 0 and
      // the operand. Range unary minus is broken in the flattening
      // backend, which negates the offset encoding directly.
      auto calc_type = integer_range_typet{range_type.from(), 0};
      expr = typecast_exprt{
        minus_exprt{from_integer(0, calc_type), typecast_exprt{op, calc_type}},
        expr.type()};
    }
    else
    {
      expr = if_exprt{
        binary_relation_exprt{op, ID_ge, from_integer(0, op.type())},
        typecast_exprt{op, expr.type()},
        minus_exprt{
          from_integer(0, expr.type()), typecast_exprt{op, expr.type()}},
        expr.type()};
    }
  }
  else if(expr.id() == ID_smv_bool)
  {
    // turn into equality
    auto &op = to_smv_bool_expr(expr).op();
    if(op.type().id() == ID_bool)
      expr = op;
    else if(op.type().id() == ID_range)
    {
      auto &range = to_integer_range_type(op.type());
      if(range.includes(0))
        expr = notequal_exprt{op, to_integer_range_type(op.type()).zero_expr()};
      else
        expr = true_exprt{};
    }
    else if(op.type().id() == ID_unsignedbv)
    {
      expr = notequal_exprt{op, to_unsignedbv_type(op.type()).zero_expr()};
    }
    else if(op.type().id() == ID_signedbv)
    {
      expr = notequal_exprt{op, to_signedbv_type(op.type()).zero_expr()};
    }
    else
      PRECONDITION(false);
  }
  else if(expr.id() == ID_smv_count)
  {
    // turn into sum
    exprt::operandst addends;

    addends.reserve(expr.operands().size());
    auto zero = from_integer(0, expr.type());
    auto one = from_integer(1, expr.type());

    for(auto &op : expr.operands())
      addends.push_back(if_exprt{op, one, zero});

    expr = plus_exprt{std::move(addends), expr.type()};
  }
  else if(expr.id() == ID_smv_extend)
  {
    auto &smv_extend = to_smv_extend_expr(expr);
    expr = typecast_exprt{smv_extend.lhs(), smv_extend.type()};
  }
  else if(expr.id() == ID_smv_max)
  {
    // turn into if
    auto &max_expr = to_smv_max_expr(expr);
    expr = if_exprt{
      binary_relation_exprt{max_expr.lhs(), ID_ge, max_expr.rhs()},
      max_expr.lhs(),
      max_expr.rhs(),
      max_expr.type()};
  }
  else if(expr.id() == ID_smv_min)
  {
    // turn into if
    auto &min_expr = to_smv_min_expr(expr);
    expr = if_exprt{
      binary_relation_exprt{min_expr.lhs(), ID_le, min_expr.rhs()},
      min_expr.lhs(),
      min_expr.rhs(),
      min_expr.type()};
  }
  else if(expr.id() == ID_smv_resize)
  {
    auto &smv_resize = to_smv_resize_expr(expr);
    expr = typecast_exprt{smv_resize.lhs(), smv_resize.type()};
  }
  else if(expr.id() == ID_smv_setin)
  {
    auto &setin_expr = to_smv_setin_expr(expr);
    // lower to a predicate

    auto predicate = set_to_predicate(
      setin_expr.lhs(), setin_expr.rhs(), setin_expr.source_location());

    expr = predicate;
  }
  else if(expr.id() == ID_smv_signed_cast)
  {
    expr = typecast_exprt{to_smv_signed_cast_expr(expr).op(), expr.type()};
  }
  else if(expr.id() == ID_smv_unsigned_cast)
  {
    expr = typecast_exprt{to_smv_unsigned_cast_expr(expr).op(), expr.type()};
  }
  else if(expr.id() == ID_smv_setin)
  {
    auto &lhs = to_binary_expr(expr).lhs();
    auto &rhs = to_binary_expr(expr).rhs();
    if(rhs.type().id() == ID_smv_set)
    {
      DATA_INVARIANT(
        rhs.id() == ID_smv_set, "rhs of in must be set expression");
      // this is an 'or'
      exprt::operandst disjuncts;
      disjuncts.reserve(rhs.operands().size());
      for(auto &op : rhs.operands())
      {
        DATA_INVARIANT(
          lhs.type() == op.type(), "lhs/rhs of in must have same type");
        disjuncts.push_back(equal_exprt{lhs, op});
      }
      expr = disjunction(std::move(disjuncts));
    }
    else
    {
      // RHS is a singleton; this is equality
      expr.id(ID_equal);
      DATA_INVARIANT(
        lhs.type() == rhs.type(), "lhs/rhs of in must have same type");
    }
  }
  else if(expr.id() == ID_smv_toint)
  {
    auto &op = to_smv_toint_expr(expr).op();
    expr = typecast_exprt{op, expr.type()};
  }
  else if(expr.id() == ID_smv_word1)
  {
    auto &op = to_smv_word1_expr(expr).op();
    auto zero = from_integer(0, expr.type());
    auto one = from_integer(1, expr.type());
    expr = if_exprt{op, std::move(one), std::move(zero)};
  }
  else if(expr.id() == ID_smv_bitimplies)
  {
    // we'll lower a->b to !a|b
    auto &implies = to_smv_bitimplies_expr(expr);
    expr = bitor_exprt{bitnot_exprt{implies.op0()}, implies.op1()};
  }
  else if(expr.id() == ID_smv_bit_selection)
  {
    // we'll lower to extractbits
    auto &bit_selection = to_ternary_expr(expr);
    expr = extractbits_exprt{
      bit_selection.op0(), bit_selection.op2(), bit_selection.type()};
  }
  else if(expr.id() == ID_smv_cases)
  {
    // rewrite into a 'cond' expression
    auto cond_expr = to_smv_cases_expr(expr).lower();
    expr = std::move(cond_expr);
  }
  else if(expr.id() == ID_typecast)
  {
    auto &typecast_expr = to_typecast_expr(expr);
    auto &src_type = typecast_expr.op().type();
    auto &dest_type = typecast_expr.type();

    // enumeration to enumeration -- lower to cond
    if(src_type.id() == ID_enumeration && dest_type.id() == ID_smv_enumeration)
    {
      auto lowered_dest_type = dest_type;
      lower(lowered_dest_type);

      auto &src_elements = to_enumeration_type(src_type).elements();

      cond_exprt cond_expr{{}, lowered_dest_type};
      for(auto &element : src_elements)
      {
        cond_expr.add_case(
          equal_exprt{
            typecast_expr.op(), constant_exprt{element.id(), src_type}},
          constant_exprt{element.id(), lowered_dest_type});
      }

      expr = std::move(cond_expr);
      return; // type already set
    }
  }

  // lower the type
  lower(expr.type());
}

/*******************************************************************\

Function: smv_typecheckt::lower

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::lower(typet &type) const
{
  // lower the type
  if(type.id() == ID_smv_enumeration)
  {
    type.id(ID_enumeration);
  }
  else if(type.id() == ID_array)
  {
    // lower the element type, e.g., an enumeration
    lower(to_array_type(type).element_type());
  }
}

/*******************************************************************\

Function: smv_typecheckt::convert_expr_to

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::convert_expr_to(exprt &expr, const typet &dest_type) const
{
  const auto &src_type = expr.type();

  PRECONDITION(dest_type.is_not_nil());

  if(src_type != dest_type)
  {
    if(dest_type.id() == ID_signedbv || dest_type.id() == ID_unsignedbv)
    {
      // no implicit conversion
    }
    else if(dest_type.id() == ID_range)
    {
      if(src_type.id() == ID_range)
      {
        // range to range
        if(expr.id() == ID_constant)
        {
          // re-type the constant
          auto value = numeric_cast_v<mp_integer>(to_constant_expr(expr));
          if(to_integer_range_type(dest_type).includes(value))
          {
            expr = from_integer(value, dest_type);
            return;
          }
        }
        else if(expr.id() == ID_cond)
        {
          // re-type the cond
          bool condition = true;

          for(auto &op : expr.operands())
          {
            if(!condition)
              convert_expr_to(op, dest_type);

            condition = !condition;
          }
          expr.type() = dest_type;
          return;
        }
        else
        {
          expr = typecast_exprt{expr, dest_type};
          return;
        }
      }
      else if(src_type.id() == ID_integer)
      {
        // integer to range
        if(expr.id() == ID_constant)
        {
          // re-type the constant
          auto value = numeric_cast_v<mp_integer>(to_constant_expr(expr));
          if(to_integer_range_type(dest_type).includes(value))
          {
            expr = from_integer(value, dest_type);
            return;
          }
        }
      }
    }
    else if(dest_type.id() == ID_bool)
    {
      // legacy -- convert 0/1 to false/true
      if(src_type.id() == ID_range)
      {
        auto &range_type = to_integer_range_type(src_type);
        if(range_type.from() == 0 && range_type.to() == 0)
        {
          expr = false_exprt{};
          return;
        }
        else if(range_type.from() == 1 && range_type.to() == 1)
        {
          expr = true_exprt{};
          return;
        }
      }
    }
    else if(dest_type.id() == ID_smv_enumeration)
    {
      auto &dest_e_type = to_smv_enumeration_type(dest_type);

      if(expr.type().id() == ID_smv_enumeration)
      {
        // subset?
        if(to_smv_enumeration_type(expr.type()).is_subset_of(dest_e_type))
        {
          // yes, it's a subset
          if(expr.is_constant())
          {
            // re-type the constant
            expr.type() = dest_type;
            return;
          }
          else if(expr.id() == ID_typecast)
          {
            // created by type unions
            auto &op = to_typecast_expr(expr).op();
            if(
              expr.type().id() == ID_smv_enumeration &&
              op.type().id() == ID_smv_enumeration)
            {
              convert_expr_to(op, dest_type);
              expr = std::move(op);
              return;
            }
          }
          else // anything else
          {
            expr = typecast_exprt{std::move(expr), dest_type};
            return;
          }
        }
      }
    }
    else if(dest_type.id() == ID_smv_set)
    {
      // compute the union type; it must be equal to dest_type
      auto union_type =
        set_type_union({dest_type, src_type}, expr.find_source_location());
      if(union_type == dest_type)
        return; // ok
    }

    throw errort().with_location(expr.find_source_location())
      << "Expected expression of type `" << to_string(dest_type)
      << "', but got expression `" << to_string(expr) << "', which is of type `"
      << to_string(src_type) << "'";
  }
}

/*******************************************************************\

Function: smv_typecheckt::assignment_lhs_checks

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::assignment_lhs_checks(
  const exprt &lhs,
  smv_parse_treet::modulet::elementt::element_typet element_type)
{
  PRECONDITION(lhs.id() == ID_symbol || lhs.id() == ID_next_symbol);

  auto &identifier = lhs.get(ID_identifier);

  // The LHS must not be a define
  auto symbol_ptr = symbol_table.lookup(identifier);
  CHECK_RETURN(symbol_ptr != nullptr);
  if(define_map.find(identifier) != define_map.end())
  {
    throw errort{}.with_location(lhs.source_location())
      << "variable `" << symbol_ptr->base_name << "' already defined";
  }

  // Check for previous assignments
  auto &var = var_map[identifier];
  if(element_type == smv_parse_treet::modulet::elementt::ASSIGN_CURRENT)
  {
    if(var.assigned_current)
    {
      throw errort{}.with_location(lhs.source_location())
        << "variable `" << symbol_ptr->base_name << "' is already assigned";
    }
    else if(var.assigned_init)
    {
      throw errort{}.with_location(lhs.source_location())
        << "init(" << symbol_ptr->base_name << ") is already set";
    }
    else if(var.assigned_next)
    {
      throw errort{}.with_location(lhs.source_location())
        << "next(" << symbol_ptr->base_name << ") is already set ";
    }
    else
      var.assigned_current = true;
  }
  else if(element_type == smv_parse_treet::modulet::elementt::ASSIGN_INIT)
  {
    if(var.assigned_current)
    {
      throw errort{}.with_location(lhs.source_location())
        << "variable `" << symbol_ptr->base_name << "' is already assigned";
    }
    else if(var.assigned_init)
    {
      throw errort{}.with_location(lhs.source_location())
        << "init(" << symbol_ptr->base_name << ") is already set";
    }
    else
      var.assigned_init = true;
  }
  else if(element_type == smv_parse_treet::modulet::elementt::ASSIGN_NEXT)
  {
    if(var.assigned_current)
    {
      throw errort{}.with_location(lhs.source_location())
        << "variable `" << symbol_ptr->base_name << "' is already assigned";
    }
    else if(var.assigned_next)
    {
      throw errort{}.with_location(lhs.source_location())
        << "next(" << symbol_ptr->base_name << ") is already set";
    }
    else
      var.assigned_next = true;
  }
  else
    PRECONDITION(false);
}

/*******************************************************************\

Function: smv_typecheckt::typecheck_assignment

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck_assignment(exprt &expr)
{
  PRECONDITION(expr.id() == ID_equal);
  expr.type() = bool_typet{};

  auto &equal_expr = to_equal_expr(expr);
  auto &lhs = equal_expr.lhs();
  auto &rhs = equal_expr.rhs();

  if(rhs.type().id() == ID_smv_set)
  {
    // Sets can be assigned to scalars, which yields a nondeterministic
    // choice. First check if the set is contained in the domain of the
    // variable.
    auto &element_type = to_smv_set_type(rhs.type()).element_type();
    auto source_location = lhs.source_location();
    auto union_type = type_union(element_type, lhs.type(), source_location);
    if(union_type != lhs.type())
    {
      throw errort().with_location(source_location)
        << "Expected expression of type `" << to_string(lhs.type())
        << "', but got expression `" << to_string(rhs)
        << "', which is of type `" << to_string(element_type) << "'";
    }

    // This converts the rhs into a predicate over the lhs.
    expr = set_to_predicate(lhs, rhs, source_location);
  }
  else
  {
    convert_expr_to(rhs, lhs.type());
  }
}

/*******************************************************************\

Function: smv_typecheckt::set_to_predicate

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt smv_typecheckt::set_to_predicate(
  const exprt &variable,
  const exprt &set_expression,
  const source_locationt &source_location) const
{
  if(set_expression.type().id() == ID_smv_set)
  {
    if(set_expression.id() == ID_smv_set || set_expression.id() == ID_smv_union)
    {
      // Turn the nondeterministic choice into a
      // disjunctive constraint.
      exprt::operandst disjuncts;

      for(auto &element : set_expression.operands())
      {
        auto predicate = set_to_predicate(variable, element, source_location);
        disjuncts.push_back(std::move(predicate));
      }

      return disjunction(disjuncts);
    }
    else if(set_expression.id() == ID_smv_range)
    {
      // Turn the nondeterministic choice into a constraint.
      auto &smv_range = to_smv_range_expr(set_expression);
      auto element_type = to_smv_set_type(set_expression.type()).element_type();
      auto union_type = type_union(
        variable.type(), element_type, set_expression.source_location());
      auto var_casted = typecast_exprt::conditional_cast(variable, union_type);
      auto lower =
        typecast_exprt::conditional_cast(smv_range.from(), union_type);
      auto upper = typecast_exprt::conditional_cast(smv_range.to(), union_type);
      return and_exprt{
        binary_relation_exprt{var_casted, ID_ge, lower},
        binary_relation_exprt{var_casted, ID_le, upper}};
    }
    else if(set_expression.id() == ID_symbol)
    {
      // DEFINEs can have set type. We need to expand, and recurse.
      auto define_it =
        define_map.find(to_symbol_expr(set_expression).identifier());
      if(define_it != define_map.end())
      {
        auto &value = define_it->second.value;
        DATA_INVARIANT(
          value.type() == set_expression.type(), "define type consistency");
        return set_to_predicate(variable, value, source_location);
      }
      else
        DATA_INVARIANT(false, "set expression symbol that's not a define");
    }
    else if(set_expression.id() == ID_if)
    {
      auto if_expr = to_if_expr(set_expression);
      // c ? t : f  --->  c? p(t) : p(f)
      auto t = set_to_predicate(variable, if_expr.true_case(), source_location);
      auto f =
        set_to_predicate(variable, if_expr.false_case(), source_location);
      return if_exprt{if_expr.cond(), std::move(t), std::move(f)};
    }
    else if(set_expression.id() == ID_cond)
    {
      // c1 : v1, c2 : v2, ...  --->  c1 : p(v1), c2 : p(v2), ...
      // We do not lower first, since the lowering to if_exprt takes
      // the type of the true case, which may not be a set.
      auto &operands = set_expression.operands();
      DATA_INVARIANT(
        !operands.empty() && operands.size() % 2 == 0,
        "cond must have an even number of operands");

      exprt::operandst predicate_ops;
      predicate_ops.reserve(operands.size());

      for(std::size_t i = 0; i < operands.size(); i += 2)
      {
        predicate_ops.push_back(operands[i]);
        predicate_ops.push_back(
          set_to_predicate(variable, operands[i + 1], source_location));
      }

      return cond_exprt{std::move(predicate_ops), bool_typet{}}.lower();
    }
    else if(set_expression.id() == ID_smv_cases)
    {
      // case ... esac
      auto cond_expr = to_smv_cases_expr(set_expression).lower();
      return set_to_predicate(variable, cond_expr, source_location);
    }
    else
      PRECONDITION(false);
  }
  else
  {
    auto union_type =
      type_union(variable.type(), set_expression.type(), source_location);

    exprt copy_variable = variable;
    exprt copy_set_expression = set_expression;

    convert_expr_to(copy_variable, union_type);
    convert_expr_to(copy_set_expression, union_type);

    return equal_exprt{copy_variable, copy_set_expression};
  }
}

/*******************************************************************\

Function: smv_typecheckt::convert

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::convert(exprt &expr)
{
  for(auto &op : expr.operands())
    convert(op);

  if(expr.id() == ID_smv_identifier)
  {
    const std::string &identifier=expr.get_string(ID_identifier);

    DATA_INVARIANT(
      identifier.find("::") == std::string::npos, "conversion is done once");

    // A name declared as variable, definition or parameter in the module
    // being converted takes precedence over a global enum constant.
    if(
      local_names.find(identifier) != local_names.end() ||
      index.enum_names.find(identifier) == index.enum_names.end())
    {
      std::string id = module_identifier + "::var::" + identifier;

      expr.set(ID_identifier, id);
      expr.id(ID_symbol);
    }
    else
    {
      expr.id(ID_constant);
      expr.type() = typet(ID_smv_enumeration);
      expr.set(ID_value, identifier);
      expr.remove(ID_identifier);
    }
  }
  else if(expr.id() == ID_member)
  {
    auto &member_expr = to_member_expr(expr);
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      member_expr.compound().id() == ID_symbol,
      "unexpected complex_identifier",
      expr.pretty());

    auto tmp = to_symbol_expr(member_expr.compound());
    tmp.identifier(
      id2string(tmp.identifier()) + '.' +
      id2string(member_expr.get_component_name()));
    expr = tmp;
  }
  else if(expr.id() == ID_index)
  {
    auto &index_expr = to_index_expr(expr);

    // This could be part of a complex_identifier, or an array index.
    if(index_expr.array().id() == ID_symbol)
    {
      // look that up
      auto symbol_ptr =
        symbol_table.lookup(to_symbol_expr(index_expr.array()).identifier());
      if(symbol_ptr != nullptr && symbol_ptr->type.id() == ID_array)
      {
        // a proper array -- leave as is
      }
      else
      {
        auto &index = index_expr.index();
        if(!index.is_constant())
          throw errort().with_location(expr.source_location())
            << "non-constant index for non-array";

        auto index_string = id2string(to_constant_expr(index).get_value());
        auto tmp = to_symbol_expr(index_expr.array());
        tmp.identifier(id2string(tmp.identifier()) + '.' + index_string);
        expr = tmp;
      }
    }
    else
    {
      // leave as is
    }
  }
  else if(expr.id() == ID_smv_self)
  {
    throw errort().with_location(expr.source_location())
      << "no support for self";
  }
}

/*******************************************************************\

Function: smv_typecheckt::to_string

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string smv_typecheckt::to_string(const exprt &expr) const
{
  namespacet ns{symbol_table};
  return expr2smv(expr, ns);
}

/*******************************************************************\

Function: smv_typecheckt::to_string

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string smv_typecheckt::to_string(const typet &type) const
{
  namespacet ns{symbol_table};
  return type2smv(type, ns);
}

/*******************************************************************\

Function: smv_typecheckt::typecheck

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck(smv_parse_treet::modulet::elementt &element)
{
  switch(element.element_type)
  {
  case smv_parse_treet::modulet::elementt::INIT:
    typecheck(element.expr, INIT);
    convert_expr_to(element.expr, bool_typet{});
    no_next_allowed(element.expr);
    no_CTL_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::TRANS:
    typecheck(element.expr, TRANS);
    convert_expr_to(element.expr, bool_typet{});
    no_CTL_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::CTLSPEC:
    typecheck(element.expr, CTL);
    convert_expr_to(element.expr, bool_typet{});
    no_next_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::LTLSPEC:
    typecheck(element.expr, LTL);
    convert_expr_to(element.expr, bool_typet{});
    no_next_allowed(element.expr);
    no_CTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::INVAR:
    typecheck(element.expr, INVAR);
    convert_expr_to(element.expr, bool_typet{});
    no_next_allowed(element.expr);
    no_CTL_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::FAIRNESS:
    throw errort().with_location(element.location)
      << "fairness constraints are not supported";

  case smv_parse_treet::modulet::elementt::ASSIGN_CURRENT:
    typecheck(element.lhs(), OTHER);
    typecheck(element.rhs(), OTHER);
    assignment_lhs_checks(element.lhs(), element.element_type);
    no_next_allowed(element.rhs());
    typecheck_assignment(element.expr);
    no_CTL_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::ASSIGN_INIT:
    typecheck(element.lhs(), INIT);
    typecheck(element.rhs(), INIT);
    assignment_lhs_checks(element.lhs(), element.element_type);
    no_next_allowed(element.rhs());
    typecheck_assignment(element.expr);
    no_CTL_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::ASSIGN_NEXT:
    typecheck(element.lhs(), TRANS);
    typecheck(element.rhs(), TRANS);
    assignment_lhs_checks(element.lhs(), element.element_type);
    typecheck_assignment(element.expr);
    no_CTL_allowed(element.expr);
    no_LTL_allowed(element.expr);
    return;

  case smv_parse_treet::modulet::elementt::DEFINE:
    typecheck(element.expr, OTHER);
    element.expr.type() = bool_typet{};
    return;

  case smv_parse_treet::modulet::elementt::ENUM:
  case smv_parse_treet::modulet::elementt::IVAR:
  case smv_parse_treet::modulet::elementt::VAR:
    return;
  }
}

/*******************************************************************\

Function: smv_typecheckt::convert

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::convert(smv_parse_treet::modulet::elementt &element)
{
  convert(element.expr);
}

/*******************************************************************\

Function: smv_typecheckt::variable_checks

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::variable_checks(
  const smv_parse_treet::modulet &module) const
{
  std::unordered_set<irep_idt, irep_id_hash> enums, defines, vars, parameters;

  for(const auto &parameter : module.parameters)
    parameters.insert(parameter);

  for(const auto &element : module.elements)
  {
    if(element.is_var() || element.is_ivar())
    {
      irep_idt base_name = merge_complex_identifier(element.expr);
      auto location = element.expr.source_location();

      // already used as enum?
      if(enums.find(base_name) != enums.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as enum";
      }

      // already used as a parameter?
      if(parameters.find(base_name) != parameters.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as a parameter";
      }

      // already used as variable?
      if(vars.find(base_name) != vars.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as variable";
      }

      // already used as define?
      if(defines.find(base_name) != defines.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as define";
      }

      vars.insert(base_name);
    }
    else if(element.is_define())
    {
      irep_idt base_name = merge_complex_identifier(element.lhs());
      auto location = to_equal_expr(element.expr).lhs().source_location();

      // already used as enum?
      if(enums.find(base_name) != enums.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as enum";
      }

      // already used as a parameter?
      if(parameters.find(base_name) != parameters.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as a parameter";
      }

      // already used as variable?
      if(vars.find(base_name) != vars.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as variable";
      }

      // already used as define?
      if(defines.find(base_name) != defines.end())
      {
        throw errort{}.with_location(location)
          << "identifier " << base_name << " already used as define";
      }

      defines.insert(base_name);
    }
    else if(element.is_enum())
    {
      const auto &identifier_expr = to_smv_identifier_expr(element.expr);
      irep_idt base_name = identifier_expr.identifier();

      // already used as a parameter?
      if(parameters.find(base_name) != parameters.end())
      {
        throw errort{}.with_location(identifier_expr.source_location())
          << "identifier " << base_name << " already used as a parameter";
      }

      // already used as variable?
      if(vars.find(base_name) != vars.end())
      {
        throw errort{}.with_location(identifier_expr.source_location())
          << "identifier " << base_name << " already used as variable";
      }

      // already used as define?
      if(defines.find(base_name) != defines.end())
      {
        throw errort{}.with_location(identifier_expr.source_location())
          << "identifier " << base_name << " already used as define";
      }

      enums.insert(base_name);
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::check_enum_name_collisions

  Inputs:

 Outputs:

 Purpose: enum constants are global, but they must not capture
          same-named variables or definitions in other modules

\*******************************************************************/

void smv_typecheckt::check_enum_name_collisions() const
{
  if(index.enum_names.empty())
    return;

  for(const auto &module : smv_parse_tree.module_list)
  {
    for(const auto &parameter : module.parameters)
    {
      if(index.enum_names.find(parameter) != index.enum_names.end())
      {
        throw errort{}.with_location(module.source_location)
          << "identifier " << parameter << " already used as enum";
      }
    }

    for(const auto &element : module.elements)
    {
      if(element.is_var() || element.is_ivar())
      {
        const irep_idt base_name = declared_base_name(element.expr);
        if(index.enum_names.find(base_name) != index.enum_names.end())
        {
          throw errort{}.with_location(element.expr.source_location())
            << "identifier " << base_name << " already used as enum";
        }
      }
      else if(element.is_define())
      {
        const irep_idt base_name = declared_base_name(element.lhs());
        if(index.enum_names.find(base_name) != index.enum_names.end())
        {
          throw errort{}.with_location(element.lhs().source_location())
            << "identifier " << base_name << " already used as enum";
        }
      }
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::create_var_symbols

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::create_var_symbols(
  const smv_parse_treet::modulet::element_listt &elements)
{
  const irep_idt mode = "SMV";

  for(const auto &element : elements)
  {
    if(element.is_var() || element.is_ivar())
    {
      irep_idt base_name = merge_complex_identifier(element.expr);
      auto location = element.expr.source_location();
      irep_idt identifier =
        module_identifier + "::var::" + id2string(base_name);

      auto symbol_ptr = symbol_table.lookup(identifier);
      if(symbol_ptr != nullptr)
      {
        throw errort{}.with_location(location)
          << "variable " << base_name << " already declared, at "
          << symbol_ptr->location;
      }

      typet type = element.expr.type();

      // check the type
      check_type(type);

      symbolt symbol{identifier, std::move(type), mode};

      symbol.module = modulep->identifier;
      symbol.base_name = base_name;

      if(module_identifier == "smv::main")
        symbol.pretty_name = symbol.base_name;
      else
        symbol.pretty_name = strip_smv_prefix(symbol.name);

      if(
        symbol.type.id() == ID_smv_module_instance ||
        symbol.type.id() == ID_smv_process_module_instance)
      {
        symbol.is_input = false;
      }
      else
        symbol.is_input = true;

      symbol.is_state_var = false;
      symbol.value = nil_exprt{};
      symbol.location = location;

      symbol_table.insert(std::move(symbol));
    }
    else if(element.is_define())
    {
      irep_idt base_name = merge_complex_identifier(element.lhs());
      auto location = to_equal_expr(element.expr).lhs().source_location();
      irep_idt identifier =
        module_identifier + "::var::" + id2string(base_name);

      auto symbol_ptr = symbol_table.lookup(identifier);
      if(symbol_ptr != nullptr)
      {
        throw errort{}.with_location(location)
          << "variable `" << base_name << "' already declared, at "
          << symbol_ptr->location;
      }

      typet type;
      type.make_nil();

      symbolt symbol{identifier, std::move(type), mode};

      symbol.mode = mode;
      symbol.module = modulep->identifier;
      symbol.base_name = base_name;

      if(module_identifier == "smv::main")
        symbol.pretty_name = symbol.base_name;
      else
        symbol.pretty_name = strip_smv_prefix(symbol.name);

      symbol.value = nil_exprt{};
      symbol.is_input = true;
      symbol.is_state_var = false;
      symbol.location = location;

      symbol_table.insert(std::move(symbol));
    }
    else if(element.is_enum())
    {
      irep_idt base_name = to_smv_identifier_expr(element.expr).identifier();
      irep_idt identifier =
        module_identifier + "::var::" + id2string(base_name);

      auto symbol_ptr = symbol_table.lookup(identifier);
      if(symbol_ptr != nullptr)
      {
        throw errort{}.with_location(element.expr.source_location())
          << "enum " << base_name << " already declared, at "
          << symbol_ptr->location;
      }
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::collect_define

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::collect_define(const exprt &lhs, const exprt &rhs)
{
  if(lhs.id() != ID_symbol)
    throw errort() << "collect_define expects symbol on left hand side";

  const irep_idt &identifier = to_symbol_expr(lhs).identifier();

  auto it=symbol_table.get_writeable(identifier);

  if(it==nullptr)
  {
    throw errort() << "collect_define failed to find symbol `" << identifier
                   << "'";
  }

  symbolt &symbol=*it;

  symbol.value.make_nil();
  symbol.is_input=false;
  symbol.is_state_var=false;
  symbol.is_macro=false;

  std::pair<define_mapt::iterator, bool> result =
    define_map.insert(std::pair<irep_idt, definet>{identifier, definet{rhs}});

  if(!result.second)
  {
    throw errort().with_location(lhs.source_location())
      << "variable `" << symbol.display_name() << "' already defined";
  }
}

/*******************************************************************\

Function: smv_typecheckt::uses_next

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool smv_typecheckt::uses_next(const exprt &expr) const
{
  if(expr.id() == ID_next_symbol)
    return true;

  if(expr.id() == ID_symbol)
  {
    auto d_it = define_map.find(to_symbol_expr(expr).identifier());
    if(d_it != define_map.end())
      return d_it->second.uses_next;
  }

  for(auto &op : expr.operands())
    if(uses_next(op))
      return true;

  return false;
}

/*******************************************************************\

Function: smv_typecheckt::no_next_allowed

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::no_next_allowed(const exprt &expr) const
{
  if(uses_next(expr))
    throw errort().with_location(expr.find_source_location())
      << "next(...) is not allowed here";
}

/*******************************************************************\

Function: smv_typecheckt::no_LTL_allowed

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::no_LTL_allowed(const exprt &expr) const
{
  if(has_subexpr(
       expr,
       [](const exprt &expr)
       {
         auto id = expr.id();
         return id == ID_X || id == ID_F || id == ID_G || id == ID_smv_H ||
                id == ID_smv_O || id == ID_smv_Y || id == ID_smv_Z ||
                id == ID_U || id == ID_R || id == ID_smv_S || id == ID_smv_T;
       }))
  {
    throw errort().with_location(expr.find_source_location())
      << "LTL operator not permitted here";
  }
}

/*******************************************************************\

Function: smv_typecheckt::no_CTL_allowed

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::no_CTL_allowed(const exprt &expr) const
{
  if(has_subexpr(
       expr,
       [](const exprt &expr)
       {
         auto id = expr.id();
         return id == ID_AG || id == ID_AX || id == ID_AF || id == ID_EG ||
                id == ID_EX || id == ID_EF || id == ID_smv_EBF ||
                id == ID_smv_ABF || id == ID_smv_EBG || id == ID_smv_ABG ||
                id == ID_smv_ABU || id == ID_smv_EBU || id == ID_EU ||
                id == ID_ER || id == ID_AU || id == ID_AR;
       }))
  {
    throw errort().with_location(expr.find_source_location())
      << "CTL operator not permitted here";
  }
}

/*******************************************************************\

Function: smv_typecheckt::typecheck_define

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck_define(define_mapt::iterator define_it)
{
  definet &d = define_it->second;

  PRECONDITION(!d.typechecked);

  auto it = symbol_table.get_writeable(define_it->first);

  if(it==nullptr)
  {
    throw errort() << "convert_define failed to find symbol `"
                   << define_it->first << "'";
  }

  symbolt &symbol=*it;

  typecheck(d.value, OTHER);

  no_CTL_allowed(d.value);
  no_LTL_allowed(d.value);

  d.uses_next = uses_next(d.value);

  // DEFINE x := ... doesn't come with a type.
  // Use the type of the RHS.
  symbol.type = d.value.type();
}

/*******************************************************************\

Function: smv_typecheckt::convert_defines

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::convert_defines(exprt::operandst &invar)
{
  for(auto &define_it : define_map)
  {
    // generate constraint
    if(define_it.second.value.type().id() != ID_smv_set)
    {
      equal_exprt equality{
        symbol_exprt{define_it.first, define_it.second.value.type()},
        define_it.second.value};
      invar.push_back(equality);
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::unfinished_defines_used

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::vector<smv_typecheckt::define_mapt::iterator>
smv_typecheckt::unfinished_defines_used(const exprt &expr)
{
  // find any defines used by 'expr', and see if they are done already
  std::vector<define_mapt::iterator> result;

  expr.visit_pre(
    [&result, this](const exprt &node)
    {
      if(node.id() == ID_symbol)
      {
        auto &identifier = to_symbol_expr(node).identifier();
        auto define_it = define_map.find(identifier);
        if(define_it != define_map.end() && !define_it->second.typechecked)
          result.push_back(define_it);
      }
    });

  return result;
}

/*******************************************************************\

Function: smv_typecheckt::typecheck_defines

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck_defines()
{
  std::stack<define_mapt::iterator> queue;

  // add all defines to the queue

  for(auto define_it = define_map.begin(); define_it != define_map.end();
      ++define_it)
  {
    queue.push(define_it);
  }

  while(!queue.empty())
  {
    auto top_it = queue.top();

    // done already?
    if(top_it->second.typechecked)
    {
      queue.pop();
      continue;
    }

    top_it->second.in_progress = true;

    // find any unfinished defines used by 'top_it'
    auto unfinished_defines_used =
      this->unfinished_defines_used(top_it->second.value);

    // none? go ahead
    if(unfinished_defines_used.empty())
    {
      queue.pop();
      typecheck_define(top_it);
      top_it->second.typechecked = true;
      top_it->second.in_progress = false;
    }
    else
    {
      // queue them
      for(auto &define_it : unfinished_defines_used)
      {
        if(define_it->second.in_progress)
          throw errort() << "definition of `" << top_it->first << "' is cyclic";

        queue.push(define_it);
      }
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::convert

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::convert(smv_parse_treet::modulet &smv_module)
{
  modulep=&smv_module;

  define_map.clear();

  // Remember the names declared in this module. They take precedence over
  // global enum constants when converting expressions.
  local_names.clear();

  for(const auto &parameter : smv_module.parameters)
    local_names.insert(parameter);

  for(const auto &element : smv_module.elements)
  {
    if(element.is_var() || element.is_ivar())
      local_names.insert(merge_complex_identifier(element.expr));
    else if(element.is_define())
      local_names.insert(merge_complex_identifier(element.lhs()));
  }

  // expand the module hierarchy
  flatten_hierarchy(smv_module);

  // Now do variables/defines, which can be used before their declaration
  create_var_symbols(smv_module.elements);

  // transition relation

  {
    symbolt module_symbol;

    module_symbol.base_name=smv_module.base_name;
    module_symbol.pretty_name=smv_module.base_name;
    module_symbol.name = smv_module.identifier;
    module_symbol.module=module_symbol.name;
    module_symbol.type=typet(ID_module);
    module_symbol.mode="SMV";

    exprt::operandst trans_invar, trans_init, trans_trans;

    convert_ports(smv_module, module_symbol.type);

    // non-variable elements
    for(auto &element : smv_module.elements)
      if(!element.is_var() && !element.is_ivar())
        convert(element);

    // we first need to collect all the defines
    for(auto &element : smv_module.elements)
    {
      if(element.is_define())
        collect_define(element.lhs(), element.rhs());
    }

    // now we type check the defines
    typecheck_defines();

    // now turn them into INVARs
    convert_defines(trans_invar);

    // do the rest now: typecheck
    for(auto &element : smv_module.elements)
    {
      if(!element.is_define())
        typecheck(element);
    }

    // copy to transition system
    for(const auto &element : smv_module.elements)
    {
      if(element.is_invar())
        trans_invar.push_back(element.expr);
      else if(element.is_init())
        trans_init.push_back(element.expr);
      else if(element.is_assign_init())
        trans_init.push_back(element.expr);
      else if(element.is_assign_current())
        trans_invar.push_back(element.expr); // an in-state constraint
      else if(element.is_assign_next())
        trans_trans.push_back(element.expr);
      else if(element.is_trans())
        trans_trans.push_back(element.expr);
    }

    module_symbol.value =
        transt{ID_trans, conjunction(trans_invar), conjunction(trans_init),
               conjunction(trans_trans), module_symbol.type};

    module_symbol.pretty_name = strip_smv_prefix(module_symbol.name);

    symbol_table.add(module_symbol);
  }

  // spec

  {
    unsigned nr=1;

    for(auto &element : smv_module.elements)
    {
      if(element.is_ctlspec() || element.is_ltlspec())
      {
        symbolt spec_symbol;

        if(element.name.has_value())
          spec_symbol.base_name = element.name.value();
        else
          spec_symbol.base_name = "spec" + std::to_string(nr++);

        spec_symbol.name = id2string(smv_module.identifier) +
                           "::" + id2string(spec_symbol.base_name);
        spec_symbol.module = smv_module.identifier;
        spec_symbol.type = bool_typet();
        spec_symbol.is_property = true;
        spec_symbol.mode = "SMV";
        spec_symbol.value = element.expr;
        spec_symbol.location = element.location;
        spec_symbol.location.set_comment(to_string(element.expr));

        if(smv_module.identifier == "smv::main")
          spec_symbol.pretty_name = spec_symbol.base_name;
        else
          spec_symbol.pretty_name = strip_smv_prefix(spec_symbol.name);

        // lowering

        symbol_table.add(spec_symbol);
      }
    }
  }

  // lowering
  for(auto v_it =
        symbol_table.symbol_module_map.lower_bound(smv_module.identifier);
      v_it != symbol_table.symbol_module_map.upper_bound(smv_module.identifier);
      v_it++)
  {
    auto &symbol = symbol_table.get_writeable_ref(v_it->second);
    lower(symbol.type);
    lower(symbol.value);
  }
}

/*******************************************************************\

Function: smv_typecheckt::check_duplicate_module_names

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::check_duplicate_module_names(
  const smv_parse_treet::module_listt &module_list)
{
  std::unordered_set<irep_idt, irep_id_hash> module_names;
  for(const auto &module : module_list)
  {
    if(!module_names.insert(module.base_name).second)
    {
      throw errort().with_location(module.source_location)
        << "duplicate module name `" << module.base_name << "'";
    }
  }
}

/*******************************************************************\

Function: smv_typecheckt::typecheck

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void smv_typecheckt::typecheck()
{
  if(module_identifier != "smv::main")
    return;

  // check for duplicate module names
  check_duplicate_module_names(smv_parse_tree.module_list);

  // build the index
  index = smv_indext{smv_parse_tree};

  // check all modules for duplicate identifiers
  for(auto &module : smv_parse_tree.module_list)
    variable_checks(module);

  auto module_base_name = smv_module_base_name(module_identifier);
  auto it = index.module_map.find(module_base_name);

  if(it == index.module_map.end())
  {
    throw errort() << "failed to find module " << module_base_name;
  }

  convert(*it->second);

  // Enum constants are global, but they must not capture same-named
  // variables or definitions in other modules. This is done after
  // convert(), which reports collisions with enums of instantiated
  // modules first.
  check_enum_name_collisions();
}

/*******************************************************************\

Function: smv_typecheck

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool smv_typecheck(
  smv_parse_treet &smv_parse_tree,
  symbol_table_baset &symbol_table,
  const std::string &module_identifier,
  message_handlert &message_handler)
{
  smv_typecheckt smv_typecheck(
    smv_parse_tree, symbol_table, module_identifier, message_handler);
  return smv_typecheck.typecheck_main();
}

/*******************************************************************\

Function: smv_module_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

irep_idt smv_module_symbol(const irep_idt &base_name)
{
  return "smv::" + id2string(base_name);
}

/*******************************************************************\

Function: smv_module_base_name

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

irep_idt smv_module_base_name(const irep_idt &identifier)
{
  PRECONDITION(has_prefix(id2string(identifier), "smv::"));
  return id2string(identifier).substr(5, std::string::npos);
}
