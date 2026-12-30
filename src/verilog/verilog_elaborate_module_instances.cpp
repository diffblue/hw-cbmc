/*******************************************************************\

Module: Verilog Elaboration

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/expr_iterator.h>
#include <util/mathematical_types.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/string2int.h>

#include "verilog_lowering.h"
#include "verilog_typecheck.h"
#include "verilog_types.h"

#include <algorithm>
#include <optional>
#include <set>

/// Returns true iff the given module item is or contains a defparam
static bool has_defparam(const verilog_module_itemt &item)
{
  if(item.id() == ID_parameter_override)
    return true;
  else if(item.id() == ID_set_genvars)
    return has_defparam(to_verilog_set_genvars(item).module_item());
  else if(item.id() == ID_generate_block)
  {
    auto &items = to_verilog_generate_block(item).module_items();
    return std::any_of(items.begin(), items.end(), has_defparam);
  }
  else
    return false;
}

/// Returns true iff the first location is after the second one in the
/// same file
static bool
is_later_in_source(const source_locationt &a, const source_locationt &b)
{
  if(a.get_file() != b.get_file())
    return false;

  auto line_a = unsafe_string2unsigned(id2string(a.get_line()));
  auto line_b = unsafe_string2unsigned(id2string(b.get_line()));

  if(line_a != line_b)
    return line_a > line_b;

  return unsafe_string2unsigned(id2string(a.get_column())) >
         unsafe_string2unsigned(id2string(b.get_column()));
}

/*******************************************************************\

Function: verilog_typecheckt::process_design_element_instantiations

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::process_design_element_instantiations(
  verilog_module_exprt &verilog_module_expr)
{
  // Instantiations of design elements (modules, interfaces, programs, ...)
  // are processed in three steps:
  // 1. Create a symbol S for each _instance_
  // 2. Get values for all defparam S.parameter = ... items.
  // 3. Parameterize the design element with the parameters.

  // create the instance symbols
  for(auto &module_item : verilog_module_expr.module_items())
    elaborate_module_instances(module_item);

  // defparam. The hierarchical identifiers in these may refer to generate
  // blocks, 1800-2017 27.6, whose symbols are created once the design
  // elements are parameterized, see interface_generate_block. Until then,
  // they must not be visible elsewhere: a port connection to an interface
  // instance in a generate block would not get the parameters of that
  // instance.
  std::vector<irep_idt> block_identifiers;

  // These symbols are only needed when there is a defparam.
  auto &module_items = verilog_module_expr.module_items();
  if(std::any_of(module_items.begin(), module_items.end(), has_defparam))
  {
    for(auto &module_item : module_items)
      add_generate_block_symbols(module_item, block_identifiers);
  }

  for(auto &module_item : verilog_module_expr.module_items())
    process_parameter_override(module_item);

  for(auto &identifier : block_identifiers)
    symbol_table.remove(identifier);

  // Now parameterize the instantiated design elements, on demand, see
  // instance_sitet.
  PRECONDITION(!instance_sites.has_value());
  instance_sites.emplace();

  for(auto &module_item : verilog_module_expr.module_items())
  {
    for_each_instantiation(
      module_item,
      [this](verilog_module_itemt &item)
      {
        // Instances of built-in primitives are not parameterized; their
        // connections are type checked with the others.
        if(item.id() != ID_inst)
          return;

        auto &inst = to_verilog_inst(item);

        for(auto &instance : inst.instances())
        {
          auto identifier = hierarchical_identifier(instance.base_name());
          instance_sites->site_of_instance[identifier] =
            instance_sites->sites.size();
          instance_sites->sites.push_back(
            instance_sitet{&inst, &instance, named_blocks, genvars});
        }
      });
  }

  for(std::size_t i = 0; i < instance_sites->sites.size(); i++)
    parameterize_instance(i);

  check_default_interface_types();

  // The parameter values of an instantiation, constant-folded, are the
  // same for all of its instances.
  for(auto &site : instance_sites->sites)
    site.inst->parameter_assignments() = site.parameter_assignments;

  instance_sites.reset();

  // Then type check the port connections, in the order of the
  // instantiations. All instances are parameterized by now, so that a
  // connection may refer to the members of any instance, e.g.,
  // gen.clk_out for an instance gen that is parameterized later than the
  // instance with the connection.
  for(auto &module_item : verilog_module_expr.module_items())
  {
    for_each_instantiation(
      module_item,
      [this](verilog_module_itemt &item)
      {
        if(item.id() == ID_inst)
          typecheck_instance_connections(to_verilog_inst(item));
        else
          parameterize_instantiated_design_elements(
            to_verilog_inst_builtin(item));
      });
  }

  // Now that all instances exist, connect the members of the interfaces
  // of the interface ports to those of the bound interface instances.
  for(auto &module_item : verilog_module_expr.module_items())
  {
    for_each_instantiation(
      module_item,
      [this](verilog_module_itemt &item)
      {
        if(item.id() != ID_inst)
          return;

        for(auto &instance : to_verilog_inst(item).instances())
        {
          connect_interface_members(
            instance.connections(),
            to_module_type(ns.lookup(instance.module_identifier()).type));
        }
      });
  }
}

/*******************************************************************\

Function: verilog_typecheckt::elaborate_inst

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::elaborate_inst(
  const verilog_inst_baset &inst_module_item)
{
  for(auto &instance : inst_module_item.instances())
    elaborate_inst(inst_module_item, instance);
}

/*******************************************************************\

Function: verilog_typecheckt::elaborate_inst

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::elaborate_inst(
  const verilog_inst_baset &statement,
  const verilog_instt::instancet &op)
{
  bool primitive = statement.id() == ID_inst_builtin;

  // An array of primitive gates is a single gate whose width is
  // given by the array; see typecheck_builtin_port_connections.
  if(op.has_instance_array() && !primitive)
  {
    // 1800-2017 23.3.2: an array of instances
    elaborate_instance_array(statement, op);
    return;
  }

  irep_idt instantiated_module_identifier =
    verilog_module_symbol(statement.module_base_name());

  // add symbol for the module instance
  symbolt symbol;

  symbol.mode = mode;
  symbol.base_name = op.base_name();
  symbol.type = typet{
    primitive ? ID_primitive_module_instance : ID_verilog_module_instance};
  symbol.module = verilog_root_module_identifier();
  symbol.name = hierarchical_identifier(symbol.base_name);
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.value = verilog_module_instancet{instantiated_module_identifier};

  if(symbol_table.add(symbol))
  {
    throw errort().with_location(op.source_location())
      << "duplicate definition of identifier `" << symbol.base_name
      << "' in module `" << module_symbol().base_name << '\'';
  }
}

/*******************************************************************\

Function: verilog_typecheckt::instance_array_dimensions

  Inputs:

 Outputs:

 Purpose: Extracts the dimensions of an instance array,
          outermost (leftmost) dimension first, with the
          indices as written. Per 1800-2017 23.3.2, a dimension
          [size] is equivalent to [0:size-1].

\*******************************************************************/

verilog_typecheckt::instance_array_dimst
verilog_typecheckt::instance_array_dimensions(
  const typet &instance_array,
  const source_locationt &source_location)
{
  instance_array_dimst dims;

  for(const typet *t = &instance_array; t->id() == ID_verilog_unpacked_array;
      t = &to_type_with_subtype(*t).subtype())
  {
    const exprt &range_expr = static_cast<const exprt &>(t->find(ID_range));
    const exprt &size_expr = static_cast<const exprt &>(t->find(ID_size));

    instance_array_dimt dim;

    if(range_expr.is_not_nil())
    {
      // [left:right]
      auto range = convert_range(range_expr);
      dim.left = range.msb;
      dim.right = range.lsb;
    }
    else if(size_expr.is_not_nil())
    {
      // [size] is short for [0:size-1]
      mp_integer size = convert_integer_constant_expression(size_expr);

      if(size <= 0)
      {
        throw errort().with_location(source_location)
          << "instance array size must be positive";
      }

      dim.left = 0;
      dim.right = size - 1;
    }
    else
    {
      throw errort().with_location(source_location)
        << "instance array dimension must have a range or a size";
    }

    dims.push_back(std::move(dim));
  }

  return dims;
}

/*******************************************************************\

Function: instance_array_suffixes

  Inputs:

 Outputs:

 Purpose: Enumerates the element name suffixes of an instance
          array in declaration order, i.e., the element given
          by the leftmost index of every dimension comes first.
          E.g., the dimensions [1:0][2] yield the suffixes
          [1][0], [1][1], [0][0], [0][1].

\*******************************************************************/

static std::vector<std::string>
instance_array_suffixes(const verilog_typecheckt::instance_array_dimst &dims)
{
  std::vector<std::string> result{""};

  for(auto &dim : dims)
  {
    std::vector<std::string> next;
    next.reserve(result.size() * numeric_cast_v<std::size_t>(dim.size()));

    const mp_integer step = dim.left <= dim.right ? 1 : -1;

    for(auto &prefix : result)
    {
      for(mp_integer i = dim.left;; i += step)
      {
        next.push_back(prefix + '[' + integer2string(i) + ']');
        if(i == dim.right)
          break;
      }
    }

    result = std::move(next);
  }

  return result;
}

/*******************************************************************\

Function: verilog_typecheckt::elaborate_instance_array

  Inputs:

 Outputs:

 Purpose: Creates the symbols for an array of instances
          (1800-2017 23.3.2): one symbol per element, plus a
          symbol for the array itself, which is used to resolve
          hierarchical references to the elements.

\*******************************************************************/

void verilog_typecheckt::elaborate_instance_array(
  const verilog_inst_baset &statement,
  const verilog_instt::instancet &op)
{
  bool primitive = statement.id() == ID_inst_builtin;

  irep_idt instantiated_module_identifier =
    verilog_module_symbol(statement.module_base_name());

  auto dims =
    instance_array_dimensions(op.instance_array(), op.source_location());

  const typet instance_type{
    primitive ? ID_primitive_module_instance : ID_verilog_module_instance};

  // The symbol for the array itself.
  {
    typet array_type = instance_type;

    for(auto it = dims.rbegin(); it != dims.rend(); ++it)
    {
      array_type = verilog_array_typet{
        ID_verilog_unpacked_array,
        std::move(array_type),
        it->size(),
        std::min(it->left, it->right),
        it->left < it->right};
    }

    symbolt symbol;

    symbol.mode = mode;
    symbol.base_name = op.base_name();
    symbol.type = std::move(array_type);
    symbol.module = verilog_root_module_identifier();
    symbol.name = hierarchical_identifier(symbol.base_name);
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    symbol.value = nil_exprt{};

    if(symbol_table.add(symbol))
    {
      throw errort().with_location(op.source_location())
        << "duplicate definition of identifier `" << symbol.base_name
        << "' in module `" << module_symbol().base_name << '\'';
    }
  }

  // One symbol per element of the array.
  for(auto &suffix : instance_array_suffixes(dims))
  {
    irep_idt element_base_name = id2string(op.base_name()) + suffix;

    symbolt symbol;

    symbol.mode = mode;
    symbol.base_name = element_base_name;
    symbol.type = instance_type;
    symbol.module = verilog_root_module_identifier();
    symbol.name = hierarchical_identifier(element_base_name);
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    symbol.value = verilog_module_instancet{instantiated_module_identifier};

    if(symbol_table.add(symbol))
    {
      throw errort().with_location(op.source_location())
        << "duplicate definition of identifier `" << symbol.base_name
        << "' in module `" << module_symbol().base_name << '\'';
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::elaboate_module_instances

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::elaborate_module_instances(
  const verilog_module_itemt &module_item)
{
  if(module_item.id() == ID_inst)
  {
    elaborate_inst(to_verilog_inst(module_item));
  }
  else if(module_item.id() == ID_inst_builtin)
  {
    elaborate_inst(to_verilog_inst_builtin(module_item));
  }
  else if(module_item.id() == ID_generate_block)
  {
    auto &generate_block = to_verilog_generate_block(module_item);

    // These introduce scope, much like a named block statement.
    bool is_named = generate_block.is_named();

    if(is_named)
    {
      irep_idt base_name = generate_block.base_name();
      enter_named_block(base_name);
    }

    for(auto &item : generate_block.module_items())
      elaborate_module_instances(item);

    if(is_named)
      named_blocks.pop_back();
  }
  else if(module_item.id() == ID_set_genvars)
  {
    auto old_genvars = genvars;
    auto &set_genvars = to_verilog_set_genvars(module_item);
    genvars = set_genvars.build_map();
    elaborate_module_instances(set_genvars.module_item());
    genvars = std::move(old_genvars);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::add_generate_block_symbols

  Inputs: a module item

 Outputs: the identifiers of the symbols, appended to dest

 Purpose: Add the symbols for the scopes introduced by the generate
          blocks in the given module item.

\*******************************************************************/

void verilog_typecheckt::add_generate_block_symbols(
  const verilog_module_itemt &module_item,
  std::vector<irep_idt> &dest)
{
  if(module_item.id() != ID_generate_block)
    return;

  auto &generate_block = to_verilog_generate_block(module_item);
  bool is_named = generate_block.is_named();

  if(is_named)
  {
    auto &base_name = generate_block.base_name();
    add_named_block_symbol(base_name, generate_block.source_location());
    dest.push_back(hierarchical_identifier(base_name));
    enter_named_block(base_name);
  }

  for(auto &item : generate_block.module_items())
    add_generate_block_symbols(item, dest);

  if(is_named)
    named_blocks.pop_back();
}

/*******************************************************************\

Function: verilog_typecheckt::defparam_scope

  Inputs: the hierarchical name of an instance in a defparam

 Outputs: the scope that it refers to

 Purpose: The symbols for the instances of the design element that is
          elaborated, and for its generate blocks, exist already. Those
          for the instances below these do not, since the design elements
          of these instances are elaborated later; these instances are
          found in the source of the design element instead.

\*******************************************************************/

verilog_typecheckt::defparam_scopet
verilog_typecheckt::defparam_scope(const exprt &expr)
{
  auto symbol_scope = [](const symbolt &symbol) {
    return defparam_scopet{symbol.name, irep_idt{}, true, false};
  };

  if(expr.id() == ID_hierarchical_identifier)
  {
    auto &hierarchical_identifier_expr = to_hierarchical_identifier_expr(expr);
    auto scope = defparam_scope(hierarchical_identifier_expr.module_instance());
    auto &base_name = hierarchical_identifier_expr.item().base_name();

    const irep_idt identifier =
      id2string(scope.identifier) + '.' + id2string(base_name);

    irep_idt design_element;

    if(scope.has_symbol)
    {
      const symbolt *symbol;
      if(!ns.lookup(identifier, symbol))
        return symbol_scope(*symbol);

      const symbolt &scope_symbol = ns.lookup(scope.identifier);

      if(scope_symbol.type.id() != ID_verilog_module_instance)
      {
        throw errort().with_location(expr.source_location())
          << "identifier `" << base_name << "' not found in `"
          << scope_symbol.display_name() << '\'';
      }

      design_element = scope_symbol.value.get(ID_module);
    }
    else if(scope.is_instance_array)
    {
      throw errort().with_location(expr.source_location())
        << "defparam expected to have a module instance, but got `"
        << strip_verilog_root_prefix(scope.identifier) << '\'';
    }
    else
      design_element = scope.design_element;

    // An instance below an instance, 1800-2017 23.10.1. The design
    // element of the latter is not elaborated yet, and hence, we look
    // for the instance in its source.
    const symbolt *source_symbol;

    if(ns.lookup(id2string(design_element) + "$source", source_symbol))
    {
      throw errort().with_location(expr.source_location())
        << "module `" << strip_verilog_prefix(design_element) << "' not found";
    }

    auto &module_source =
      to_verilog_module_source(source_symbol->type.find(ID_module_source));

    for(auto &item : module_source.module_items())
    {
      if(item.id() != ID_inst)
        continue;

      auto &inst = to_verilog_inst(item);

      for(auto &instance : inst.instances())
      {
        if(instance.base_name() == base_name)
        {
          return defparam_scopet{
            identifier,
            verilog_module_symbol(inst.module_base_name()),
            false,
            instance.has_instance_array()};
        }
      }
    }

    throw errort().with_location(expr.source_location())
      << "no support for a defparam for `" << base_name << "' in module `"
      << source_symbol->base_name
      << "': only instances outside of generate blocks are supported";
  }
  else if(expr.id() == ID_verilog_bit_select)
  {
    // The elements of instance arrays, 1800-2017 23.3.2, are symbols,
    // whose name includes the indices. The same holds for the blocks of
    // a generate loop, 1800-2017 27.6. There is no symbol for the
    // sub-arrays of a multi-dimensional instance array.
    std::string suffix;
    const exprt *src = &expr;

    while(src->id() == ID_verilog_bit_select)
    {
      auto &bit_select = to_verilog_bit_select_expr(*src);
      auto index = convert_integer_constant_expression(bit_select.index());
      suffix = '[' + integer2string(index) + ']' + suffix;
      src = &bit_select.src();
    }

    auto scope = defparam_scope(*src);

    const irep_idt identifier = id2string(scope.identifier) + suffix;

    if(!scope.has_symbol)
    {
      throw errort().with_location(expr.source_location())
        << "no support for a defparam for an element of the instance array `"
        << strip_verilog_root_prefix(scope.identifier)
        << "', which is below an instance";
    }

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
    {
      throw errort().with_location(expr.source_location())
        << "defparam expected to have a module instance, but got `"
        << strip_verilog_root_prefix(identifier) << '\'';
    }

    return symbol_scope(*symbol);
  }
  else
  {
    exprt tmp = expr;
    convert_expr(tmp);

    if(tmp.id() != ID_symbol)
    {
      throw errort().with_location(expr.source_location())
        << "defparam expected to have a single level identifier";
    }

    return symbol_scope(ns.lookup(to_symbol_expr(tmp)));
  }
}

/*******************************************************************\

Function: verilog_typecheckt::defparam_target

  Inputs: the left-hand side of a defparam assignment, i.e.,
          instance.parameter

 Outputs: the identifier of the instance

 Purpose: Resolve the instance whose parameter is overridden, and check
          that the defparam may override it. The assignment is applied when
          the instance is parameterized. Anything that would not be applied
          then must be rejected here.

\*******************************************************************/

irep_idt verilog_typecheckt::defparam_target(const exprt &lhs)
{
  // the lhs must be instance.parameter
  if(lhs.id() != ID_hierarchical_identifier)
  {
    throw errort().with_location(lhs.source_location())
      << "defparam expected to have a hierarchical identifier";
  }

  auto &hierarchical_identifier_expr = to_hierarchical_identifier_expr(lhs);

  const auto scope =
    defparam_scope(hierarchical_identifier_expr.module_instance());
  const irep_idt &instance_identifier = scope.identifier;

  // the design element of the instance
  irep_idt design_element;

  if(scope.has_symbol)
  {
    const symbolt &instance_symbol = ns.lookup(instance_identifier);

    if(instance_symbol.type.id() != ID_verilog_module_instance)
    {
      throw errort().with_location(lhs.source_location())
        << "defparam expected to have a module instance, but got `"
        << strip_verilog_root_prefix(instance_identifier) << '\'';
    }

    design_element = instance_symbol.value.get(ID_module);
  }
  else
  {
    if(scope.is_instance_array)
    {
      throw errort().with_location(lhs.source_location())
        << "defparam expected to have a module instance, but got `"
        << strip_verilog_root_prefix(instance_identifier) << '\'';
    }

    design_element = scope.design_element;
  }

  if(!has_prefix(
       id2string(instance_identifier),
       id2string(hierarchical_identifier(irep_idt{}))))
  {
    if(named_blocks.empty())
    {
      // This is allowed by 1800-2017 23.10.1, but the instance may have
      // been parameterized already.
      throw errort().with_location(lhs.source_location())
        << "no support for a defparam for `"
        << strip_verilog_root_prefix(instance_identifier)
        << "', which is outside of the module that contains the defparam";
    }
    else
    {
      // 1800-2017 23.10.1: a defparam in a hierarchy in or under a generate
      // block instance must not change a parameter value outside of that
      // hierarchy.
      throw errort().with_location(lhs.source_location())
        << "defparam must not change a parameter of `"
        << strip_verilog_root_prefix(instance_identifier)
        << "', which is outside of the generate block that contains the "
           "defparam";
    }
  }

  // Is there such a parameter? An unknown module is diagnosed when it is
  // instantiated.
  const symbolt *source_symbol;

  if(!ns.lookup(id2string(design_element) + "$source", source_symbol))
  {
    auto &parameter_base_name = hierarchical_identifier_expr.item().base_name();

    auto &module_source =
      to_verilog_module_source(source_symbol->type.find(ID_module_source));

    // The parameters that can be overridden; local parameters in the
    // parameter port list cannot (1800-2017 6.20.1).
    std::vector<const verilog_declt *> declarations;

    for(auto &declaration : module_source.parameter_port_decls())
      if(declaration.id() != ID_local_parameter_decl)
        declarations.push_back(&declaration);

    for(auto &item : module_source.module_items())
      if(item.id() == ID_parameter_decl)
        declarations.push_back(&to_verilog_parameter_decl(item));

    const verilog_declt *parameter_declaration = nullptr;

    for(auto declaration : declarations)
      for(auto &declarator : declaration->declarators())
        if(declarator.base_name() == parameter_base_name)
          parameter_declaration = declaration;

    if(parameter_declaration == nullptr)
    {
      throw errort().with_location(lhs.source_location())
        << "`" << parameter_base_name << "' is not a parameter of module `"
        << source_symbol->base_name << "' that can be overridden";
    }

    // 1800-2017 6.20.3: a type parameter cannot be overridden by a
    // defparam.
    if(parameter_declaration->type().id() == ID_type)
    {
      throw errort().with_location(lhs.source_location())
        << "`" << parameter_base_name << "' is a type parameter of module `"
        << source_symbol->base_name << "', which a defparam cannot override";
    }
  }

  return instance_identifier;
}

/*******************************************************************\

Function: verilog_typecheckt::process_parameter_override

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::process_parameter_override(
  const verilog_parameter_overridet &module_item)
{
  for(auto &assignment : module_item.assignments())
  {
    auto module_instance = defparam_target(assignment.lhs());

    auto parameter_base_name =
      to_hierarchical_identifier_expr(assignment.lhs()).item().base_name();

    // The rhs must be a constant at this point.
    exprt rhs_value = from_integer(
      convert_integer_constant_expression(assignment.rhs()), integer_typet{});

    rhs_value.add_source_location() = assignment.lhs().source_location();

    // Store the assignment. The last defparam for a parameter in the source
    // text has priority (1800-2017 23.10.1). One that was passed on from an
    // instance above may be later.
    auto &instance_defparams = defparams[module_instance];
    auto defparam_it = instance_defparams.find(parameter_base_name);

    if(
      defparam_it == instance_defparams.end() ||
      !is_later_in_source(
        defparam_it->second.source_location(), rhs_value.source_location()))
    {
      instance_defparams[parameter_base_name] = std::move(rhs_value);
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::process_parameter_override

  Inputs:

 Outputs:

 Purpose: Do the defparams of the given module item, in their scope and
          with their genvar values.

\*******************************************************************/

void verilog_typecheckt::process_parameter_override(
  const verilog_module_itemt &item)
{
  // Do defparam, also known as 'parameter override'.
  // These must all be done before any module instantiation,
  // which use the parameters.
  if(item.id() == ID_parameter_override)
  {
    process_parameter_override(to_verilog_parameter_override(item));
  }
  else if(item.id() == ID_generate_block)
  {
    auto &generate_block = to_verilog_generate_block(item);

    // These introduce scope, much like a named block statement.
    bool is_named = generate_block.is_named();

    if(is_named)
      enter_named_block(generate_block.base_name());

    for(auto &sub_item : generate_block.module_items())
      process_parameter_override(sub_item);

    if(is_named)
      named_blocks.pop_back();
  }
  else if(item.id() == ID_set_genvars)
  {
    auto old_genvars = genvars;
    auto &set_genvars = to_verilog_set_genvars(item);
    genvars = set_genvars.build_map();
    process_parameter_override(set_genvars.module_item());
    genvars = std::move(old_genvars);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::for_each_instantiation

  Inputs:

 Outputs:

 Purpose: Apply the given function to the design element
          instantiations of the given module item, in their scope and
          with their genvar values.

\*******************************************************************/

void verilog_typecheckt::for_each_instantiation(
  verilog_module_itemt &module_item,
  const std::function<void(verilog_module_itemt &)> &f)
{
  if(module_item.id() == ID_inst || module_item.id() == ID_inst_builtin)
  {
    f(module_item);
  }
  else if(module_item.id() == ID_generate_block)
  {
    auto &generate_block = to_verilog_generate_block(module_item);

    // These introduce scope, much like a named block statement.
    bool is_named = generate_block.is_named();

    if(is_named)
    {
      irep_idt base_name = generate_block.base_name();
      enter_named_block(base_name);
    }

    for(auto &item : generate_block.module_items())
      for_each_instantiation(item, f);

    if(is_named)
      named_blocks.pop_back();
  }
  else if(module_item.id() == ID_set_genvars)
  {
    auto old_genvars = genvars;
    auto &set_genvars = to_verilog_set_genvars(module_item);
    genvars = set_genvars.build_map();
    for_each_instantiation(set_genvars.module_item(), f);
    genvars = std::move(old_genvars);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::instance_site

  Inputs: the identifier of an instance, or of an element of an array
          of instances

 Outputs: the site of the instance, or of the array of instances, if
          it is an instance of the design element

 Purpose:

\*******************************************************************/

std::optional<std::size_t>
verilog_typecheckt::instance_site(const irep_idt &identifier) const
{
  PRECONDITION(instance_sites.has_value());

  std::string name = id2string(identifier);

  while(true)
  {
    auto site_it = instance_sites->site_of_instance.find(name);

    if(site_it != instance_sites->site_of_instance.end())
      return site_it->second;

    // an element of an array of instances, e.g., f[1]
    auto bracket = name.rfind('[');

    if(name.empty() || name.back() != ']' || bracket == std::string::npos)
      return {};

    name.resize(bracket);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::instance_site_dependencies

  Inputs:

 Outputs: the sites of the interface instances that are bound to the
          interface ports of the instance at the given site

 Purpose:

\*******************************************************************/

std::set<std::size_t>
verilog_typecheckt::instance_site_dependencies(std::size_t index) const
{
  std::set<std::size_t> result;

  for(auto &[port, actual] :
      instance_sites->sites[index].interface_port_actuals)
  {
    for(auto it = actual.depth_cbegin(); it != actual.depth_cend(); ++it)
    {
      if(it->id() != ID_symbol)
        continue;

      auto site = instance_site(to_symbol_expr(*it).identifier());

      if(site.has_value())
        result.insert(*site);
    }
  }

  return result;
}

/*******************************************************************\

Function: verilog_typecheckt::in_instance_scope

  Inputs:

 Outputs:

 Purpose: Run the given function in the scope of the instantiation at
          the given site. An instance may be parameterized on demand
          from within a function, e.g., for $bits(f.q) in the body of a
          constant function that a parameter value calls, and hence,
          the function and the state of the interpreter are left, too.

\*******************************************************************/

void verilog_typecheckt::in_instance_scope(
  std::size_t index,
  const std::function<void()> &f)
{
  auto &site = instance_sites->sites[index];

  auto old_named_blocks = std::move(named_blocks);
  auto old_genvars = std::move(genvars);
  auto old_function_or_task_name = function_or_task_name;
  auto old_vars = std::move(vars);

  named_blocks = site.named_blocks;
  genvars = site.genvars;
  function_or_task_name = irep_idt{};
  vars.clear();

  f();

  named_blocks = std::move(old_named_blocks);
  genvars = std::move(old_genvars);
  function_or_task_name = old_function_or_task_name;
  vars = std::move(old_vars);
}

/*******************************************************************\

Function: verilog_typecheckt::parameterize_instance

  Inputs:

 Outputs:

 Purpose: Parameterize the instance at the given site, if it is to do:
          evaluate its parameter values and the connections of its
          interface ports, and instantiate its design element once the
          interface instances that are bound to its interface ports are
          parameterized. The port connections are type checked later,
          see process_design_element_instantiations.

\*******************************************************************/

void verilog_typecheckt::parameterize_instance(std::size_t index)
{
  auto &site = instance_sites->sites[index];

  if(site.state != instance_sitet::statet::TO_DO)
    return;

  site.state = instance_sitet::statet::IN_PROGRESS;
  instance_sites->stack.push_back(index);

  in_instance_scope(
    index,
    [this, &site]()
    {
      site.parameter_assignments =
        folded_parameter_assignments(site.inst->parameter_assignments());

      const irep_idt design_element_identifier =
        verilog_module_symbol(id2string(site.inst->module_base_name()));

      site.interface_port_actuals =
        interface_port_actuals(design_element_identifier, *site.instance);
    });

  site.state = instance_sitet::statet::WAITING;

  for(auto dependency : instance_site_dependencies(index))
  {
    // The instance may have been instantiated on demand meanwhile.
    if(site.state == instance_sitet::statet::DONE)
      break;

    wait_for_instance(dependency);
  }

  if(site.state != instance_sitet::statet::DONE)
    instantiate_instance(index);

  instance_sites->stack.pop_back();
}

/*******************************************************************\

Function: verilog_typecheckt::wait_for_instance

  Inputs:

 Outputs:

 Purpose: Parameterize the interface instance at the given site, which
          is bound to an interface port of the instance that waits.

\*******************************************************************/

void verilog_typecheckt::wait_for_instance(std::size_t dependency)
{
  auto &sites = *instance_sites;
  auto &bound = sites.sites[dependency];

  switch(bound.state)
  {
  case instance_sitet::statet::TO_DO:
    parameterize_instance(dependency);
    break;

  case instance_sitet::statet::IN_PROGRESS:
    // A cycle: the parameter values or the port connections of the bound
    // instance refer to a member of the instance that waits. The port
    // gets the default interface type, see check_default_interface_types.
    break;

  case instance_sitet::statet::WAITING:
  {
    // A cycle. If it is one of interface port connections alone, e.g.,
    // of two interface instances that are bound to each other's
    // interface ports, the port has no default interface type: the
    // interface under the port would have such a port again. Otherwise,
    // a site in progress on the cycle refers to a member of an instance,
    // and the port gets the default interface type, as above.
    auto &stack = sites.stack;
    auto bound_it = std::find(stack.begin(), stack.end(), dependency);

    bool member_reference = std::any_of(
      bound_it,
      stack.end(),
      [&sites](std::size_t i)
      { return sites.sites[i].state == instance_sitet::statet::IN_PROGRESS; });

    if(!member_reference)
    {
      throw errort().with_location(bound.inst->source_location())
        << "cyclic interface port connections";
    }

    break;
  }

  case instance_sitet::statet::DONE:
    break;
  }
}

/*******************************************************************\

Function: verilog_typecheckt::complete_instance

  Inputs:

 Outputs:

 Purpose: Instantiate the instance at the given site, which waits for
          the interface instances that are bound to its interface ports,
          right away, since one of its members is referred to. The ports
          that are bound to instances that are in progress get the
          default interface type, see check_default_interface_types.

\*******************************************************************/

void verilog_typecheckt::complete_instance(std::size_t index)
{
  auto &site = instance_sites->sites[index];

  PRECONDITION(site.state == instance_sitet::statet::WAITING);

  // not to be instantiated on demand again meanwhile
  site.state = instance_sitet::statet::IN_PROGRESS;

  for(auto dependency : instance_site_dependencies(index))
  {
    if(instance_sites->sites[dependency].state == instance_sitet::statet::TO_DO)
      parameterize_instance(dependency);
  }

  instantiate_instance(index);
}

/*******************************************************************\

Function: verilog_typecheckt::instantiate_instance

  Inputs:

 Outputs:

 Purpose: Instantiate the design element of the instance at the given
          site, with its parameter values and the interface types of
          the interface instances that are bound to its interface ports.

\*******************************************************************/

void verilog_typecheckt::instantiate_instance(std::size_t index)
{
  auto &sites = *instance_sites;
  auto &site = sites.sites[index];

  // The ports that are bound to instances that are not parameterized yet
  // get the default interface type.
  for(auto &[port, actual] : site.interface_port_actuals)
  {
    for(auto it = actual.depth_cbegin(); it != actual.depth_cend(); ++it)
    {
      if(it->id() != ID_symbol)
        continue;

      auto bound = instance_site(to_symbol_expr(*it).identifier());

      if(
        bound.has_value() &&
        sites.sites[*bound].state != instance_sitet::statet::DONE)
      {
        sites.default_ports.emplace_back(index, port);
        break;
      }
    }
  }

  in_instance_scope(
    index,
    [this, &site]()
    {
      auto &inst = *site.inst;
      auto &instance = *site.instance;

      const irep_idt &design_element_base_name = inst.module_base_name();

      const irep_idt design_element_identifier =
        verilog_module_symbol(id2string(design_element_base_name));

      // The parameter assignments, and those of the interface ports,
      // which give the interface types of the ports.
      auto parameter_assignments = site.parameter_assignments;

      for(auto &assignment :
          interface_port_assignments(site.interface_port_actuals))
      {
        parameter_assignments.push_back(std::move(assignment));
      }

      if(instance.instance_array().is_not_nil())
      {
        // 1800-2017 23.3.2: instantiate the design element for each
        // element of the instance array
        parameterize_instance_array(
          inst, instance, design_element_identifier, parameter_assignments);
        return;
      }

      const irep_idt instance_identifier =
        hierarchical_identifier(instance.base_name());

      verilog_instantiationt instantiation{
        parameter_assignments, defparams[instance_identifier]};

      // An interface instance is the interface type of the interface
      // ports that it is bound to.
      set_instantiation(
        symbol_table_lookup(instance_identifier), instantiation);

      irep_idt new_design_element_identifier = instantiate_design_element(
        inst.source_location(),
        design_element_identifier,
        design_element_base_name,
        instance_identifier,
        instantiation.parameter_assignments,
        instantiation.defparams);

      instance.identifier(instance_identifier);
      instance.module_identifier(new_design_element_identifier);

      symbolt &instance_symbol = symbol_table_lookup(instance_identifier);

      // fix the design element in the instance symbol
      instance_symbol.value.set(ID_module, new_design_element_identifier);
    });

  site.state = instance_sitet::statet::DONE;
}

/*******************************************************************\

Function: verilog_typecheckt::parameterize_instance_on_demand

  Inputs:

 Outputs:

 Purpose: A member of the given instance is referred to, e.g., in a
          parameter value of another instance, and is not found. If the
          instance is not parameterized yet, parameterize it now.

\*******************************************************************/

bool verilog_typecheckt::parameterize_instance_on_demand(
  const irep_idt &instance_identifier,
  const source_locationt &location)
{
  if(!instance_sites.has_value())
    return false;

  auto index = instance_site(instance_identifier);

  if(!index.has_value())
    return false;

  switch(instance_sites->sites[*index].state)
  {
  case instance_sitet::statet::TO_DO:
    parameterize_instance(*index);
    return true;

  case instance_sitet::statet::WAITING:
    complete_instance(*index);
    return true;

  case instance_sitet::statet::IN_PROGRESS:
    throw errort().with_location(location)
      << "cyclic dependency on the members of instance `"
      << strip_verilog_root_prefix(instance_identifier) << '\'';

  case instance_sitet::statet::DONE:
    return false;
  }

  UNREACHABLE;
}

/*******************************************************************\

Function: verilog_typecheckt::check_default_interface_types

  Inputs:

 Outputs:

 Purpose: An interface port that is bound to an instance whose
          parameter values or port connections refer to a member of the
          instance with the port, e.g., u in
            M u(.b(i)); I #($bits(u.z)) i();
          has the default interface type. That is an error unless the
          bound instance has that interface type.

\*******************************************************************/

void verilog_typecheckt::check_default_interface_types()
{
  for(auto &[index, port] : instance_sites->default_ports)
  {
    auto &site = instance_sites->sites[index];
    auto &actual = site.interface_port_actuals.at(port);

    // the instance, or the elements of the array of instances
    std::vector<irep_idt> instance_identifiers;

    in_instance_scope(
      index,
      [this, &site, &instance_identifiers]()
      {
        auto &instance = *site.instance;

        if(instance.instance_array().is_nil())
        {
          instance_identifiers.push_back(
            hierarchical_identifier(instance.base_name()));
        }
        else
        {
          auto dims = instance_array_dimensions(
            instance.instance_array(), instance.source_location());

          for(auto &suffix : instance_array_suffixes(dims))
          {
            instance_identifiers.push_back(hierarchical_identifier(
              id2string(instance.base_name()) + suffix));
          }
        }
      });

    for(auto &instance_identifier : instance_identifiers)
    {
      auto port_identifier =
        id2string(instance_identifier) + '.' + id2string(port);

      const symbolt *port_symbol;
      if(ns.lookup(port_identifier, port_symbol))
        continue;

      if(!same_interface_type(port_identifier, port_symbol->type, actual))
      {
        throw errort().with_location(site.inst->source_location())
          << "cyclic interface port connections: port `" << port << "' of `"
          << strip_verilog_root_prefix(instance_identifier)
          << "' is bound to an interface instance whose interface type "
             "depends on `"
          << strip_verilog_root_prefix(instance_identifier) << '\'';
      }
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::folded_parameter_assignments

  Inputs:

 Outputs:

 Purpose: The given parameter assignments of an instantiation, with
          their values constant-folded. These must be constants. Type
          parameters are left as they are.

\*******************************************************************/

exprt::operandst verilog_typecheckt::folded_parameter_assignments(
  exprt::operandst parameter_assignments)
{
  for(auto &assignment : parameter_assignments)
  {
    // Preserve the location.
    if(assignment.id() == ID_named_parameter_assignment)
    {
      auto &value = static_cast<exprt &>(assignment.add(ID_value));
      if(value.id() == ID_type)
      {
        // leave as is
      }
      else
      {
        // constant-fold
        convert_expr(value);
        value = elaborate_constant_expression_check(value).with_source_location(
          assignment);
      }
    }
    else
    {
      if(assignment.id() == ID_type)
      {
        // leave as is
      }
      else
      {
        // constant-fold
        convert_expr(assignment);
        assignment = elaborate_constant_expression_check(assignment)
                       .with_source_location(assignment);
      }
    }
  }

  return parameter_assignments;
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_instance_connections

  Inputs:

 Outputs:

 Purpose: Type check the port connections of the instances of an
          instantiation, whose design elements are parameterized, and
          expand instance arrays into their elements.

\*******************************************************************/

void verilog_typecheckt::typecheck_instance_connections(verilog_instt &inst)
{
  verilog_instt::instancest new_instances;
  new_instances.reserve(inst.instances().size());

  for(auto &instance : inst.instances())
  {
    if(instance.instance_array().is_not_nil())
    {
      // 1800-2017 23.3.2: expand the instance array into
      // one instance per element
      expand_instance_array(instance, new_instances);
      continue;
    }

    const symbolt &parameterized_design_element_symbol =
      symbol_table_lookup(instance.module_identifier());

    // check the port connections
    typecheck_port_connections(instance, parameterized_design_element_symbol);

    new_instances.push_back(std::move(instance));
  }

  inst.instances() = std::move(new_instances);
}

/*******************************************************************\

Function: verilog_typecheckt::parameterize_instance_array

  Inputs:

 Outputs:

 Purpose: Instantiates the design element for each element of an
          array of instances (1800-2017 23.3.2), with the given
          parameter assignments, which include those of the interface
          ports. The port connections are split up later, see
          expand_instance_array.

\*******************************************************************/

void verilog_typecheckt::parameterize_instance_array(
  const verilog_instt &inst,
  const verilog_instt::instancet &instance,
  const irep_idt &design_element_identifier,
  const exprt::operandst &parameter_assignments)
{
  const irep_idt &design_element_base_name = inst.module_base_name();

  auto dims = instance_array_dimensions(
    instance.instance_array(), instance.source_location());

  // Instantiate the design element for each element of the array.
  for(auto &suffix : instance_array_suffixes(dims))
  {
    irep_idt element_base_name = id2string(instance.base_name()) + suffix;
    irep_idt element_identifier = hierarchical_identifier(element_base_name);

    // add relevant defparam assignments
    auto &instance_defparams = defparams[element_identifier];

    // An interface instance is the interface type of the interface ports
    // that it is bound to.
    set_instantiation(
      symbol_table_lookup(element_identifier),
      verilog_instantiationt{parameter_assignments, instance_defparams});

    irep_idt element_design_element_identifier = instantiate_design_element(
      inst.source_location(),
      design_element_identifier,
      design_element_base_name,
      element_identifier,
      parameter_assignments,
      instance_defparams);

    // fix the design element in the instance symbol
    symbolt &element_symbol = symbol_table_lookup(element_identifier);
    element_symbol.value.set(ID_module, element_design_element_identifier);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::expand_instance_array

  Inputs:

 Outputs:

 Purpose: Expands an array of instances (1800-2017 23.3.2), whose
          elements are parameterized, into one instance per element,
          splitting up the port connections as required by 1800-2017
          23.3.3.

\*******************************************************************/

void verilog_typecheckt::expand_instance_array(
  const verilog_instt::instancet &instance,
  verilog_instt::instancest &dest)
{
  auto dims = instance_array_dimensions(
    instance.instance_array(), instance.source_location());

  auto suffixes = instance_array_suffixes(dims);

  const mp_integer number_of_elements = suffixes.size();

  // The elements, which parameterize_instance_array has instantiated.
  std::vector<irep_idt> element_base_names, element_identifiers,
    element_design_elements;

  element_base_names.reserve(suffixes.size());
  element_identifiers.reserve(suffixes.size());
  element_design_elements.reserve(suffixes.size());

  for(auto &suffix : suffixes)
  {
    irep_idt element_base_name = id2string(instance.base_name()) + suffix;
    irep_idt element_identifier = hierarchical_identifier(element_base_name);

    element_base_names.push_back(element_base_name);
    element_identifiers.push_back(element_identifier);
    element_design_elements.push_back(
      symbol_table_lookup(element_identifier).value.get(ID_module));
  }

  // Now do the port connections. All elements have the same list
  // of ports; use the ports of the first element to resolve the
  // connections.
  const auto first_ports =
    to_module_type(symbol_table_lookup(element_design_elements.front()).type)
      .declared_ports();

  // 'no connection' is one connection that is nil
  exprt::operandst connections = instance.connections();

  if(connections.size() == 1 && connections.front().is_nil())
    connections.clear();

  const bool named = instance.named_port_connections();

  // The connection values, converted, with the index of the port
  // they connect to.
  struct resolved_connectiont
  {
    std::size_t port_index;
    exprt value;
  };

  std::vector<resolved_connectiont> resolved_connections;
  resolved_connections.reserve(connections.size());

  auto convert_connection = [this](exprt &op, const module_typet::portt &port)
  {
    if(op.is_nil())
    {
      // *not* connected
    }
    else if(is_interface_array_type(port.type()))
    {
      // An array of interface ports, 1800-2017 25.4, is connected to an
      // assignment pattern of interface instances, or to another array
      // of interfaces.
      typecheck_interface_array_port_connection(op, port.type());
    }
    else if(op.id() == ID_verilog_identifier)
    {
      // IEEE 1800 2017 6.10 allows implicit declarations of nets when
      // used in a port connection.
      op = convert_verilog_identifier(
        to_verilog_identifier_expr(op), bool_typet{});
    }
    else
      convert_expr(op);
  };

  if(named)
  {
    std::set<irep_idt> assigned_ports;

    for(auto &connection : connections)
    {
      if(connection.id() == ID_verilog_wildcard_port_connection)
      {
        throw errort{}.with_location(connection.source_location())
          << "no support for wildcard port connections on instance arrays";
      }

      if(connection.id() != ID_verilog_named_port_connection)
      {
        throw errort().with_location(instance.source_location())
          << "expected a named port connection";
      }

      auto &named_port_connection =
        to_verilog_named_port_connection(connection);

      const irep_idt &base_name =
        to_verilog_identifier_expr(named_port_connection.port()).base_name();

      if(assigned_ports.find(base_name) != assigned_ports.end())
      {
        throw errort().with_location(connection.source_location())
          << "port name " << base_name << " assigned twice";
      }

      assigned_ports.insert(base_name);

      std::optional<std::size_t> port_index;

      for(std::size_t p = 0; p < first_ports.size(); p++)
        if(first_ports[p].base_name() == base_name)
        {
          port_index = p;
          break;
        }

      if(!port_index.has_value())
      {
        throw errort().with_location(connection.source_location())
          << "port name " << base_name << " not found";
      }

      exprt value = named_port_connection.value();
      convert_connection(value, first_ports[*port_index]);

      resolved_connections.push_back({*port_index, std::move(value)});
    }
  }
  else // positional connections
  {
    if(connections.size() != first_ports.size())
    {
      throw errort().with_location(instance.source_location())
        << "wrong number of port connections: expected " << first_ports.size()
        << " but got " << connections.size();
    }

    for(std::size_t p = 0; p < connections.size(); p++)
    {
      exprt value = connections[p];
      convert_connection(value, first_ports[p]);
      resolved_connections.push_back({p, std::move(value)});
    }
  }

  // Create one instance per element of the array.
  for(std::size_t k = 0; k < suffixes.size(); k++)
  {
    const auto &ports =
      to_module_type(symbol_table_lookup(element_design_elements[k]).type)
        .ports();

    exprt::operandst element_connections;
    element_connections.reserve(resolved_connections.size());

    for(auto &resolved : resolved_connections)
    {
      const auto &port = ports[resolved.port_index];

      exprt element_value = resolved.value.is_nil()
                              ? resolved.value
                              : instance_array_element_connection(
                                  resolved.value,
                                  port.type(),
                                  dims,
                                  number_of_elements,
                                  k,
                                  instance.source_location());

      if(
        element_value.is_not_nil() &&
        port.type().id() != ID_verilog_module_instance &&
        !is_interface_array_type(port.type()))
      {
        // 1800-2017 6.5: "Variables cannot be connected to either side of
        // an inout port." The actual connected to an inout port must be a
        // net, not a variable.
        if(port.direction() == ID_inout)
          check_inout_connection(element_value, port);

        // like typecheck_port_connection
        if(port.output())
          check_lhs(element_value, A_CONTINUOUS);
        else if(port.direction() != ID_verilog_ref)
          assignment_conversion(element_value, port.type());
      }

      if(named)
      {
        auto port_expr =
          symbol_exprt{port.identifier(), port.type()}.with_source_location(
            instance.source_location());

        element_connections.push_back(
          verilog_inst_baset::named_port_connectiont{
            std::move(port_expr), std::move(element_value)});
      }
      else
        element_connections.push_back(std::move(element_value));
    }

    verilog_instt::instancet element = instance; // copy
    element.remove(ID_verilog_instance_array);
    element.base_name(element_base_names[k]);
    element.identifier(element_identifiers[k]);
    element.module_identifier(element_design_elements[k]);
    element.connections() = std::move(element_connections);

    dest.push_back(std::move(element));
  }
}

/*******************************************************************\

Function: instance_array_types_match

  Inputs:

 Outputs:

 Purpose: True iff a connection of the given type connects to a
          port of the given type without splitting.

\*******************************************************************/

static std::optional<mp_integer> instance_array_vector_width(const typet &type)
{
  if(type.id() == ID_bool)
    return mp_integer{1};
  else if(
    type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
    type.id() == ID_verilog_unsignedbv || type.id() == ID_verilog_signedbv)
  {
    return string2integer(type.get_string(ID_width));
  }
  else
    return {};
}

static bool instance_array_types_match(const typet &a, const typet &b)
{
  if(
    a.id() == ID_array && b.id() == ID_array &&
    a.get(ID_C_verilog_type) == ID_verilog_unpacked_array &&
    b.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    auto &array_a = to_verilog_array_type(a);
    auto &array_b = to_verilog_array_type(b);
    return array_a.size_int() == array_b.size_int() &&
           instance_array_types_match(
             array_a.element_type(), array_b.element_type());
  }

  auto width_a = instance_array_vector_width(a);
  auto width_b = instance_array_vector_width(b);

  return width_a.has_value() && width_b.has_value() && *width_a == *width_b;
}

/*******************************************************************\

Function: verilog_typecheckt::instance_array_element_connection

  Inputs:

 Outputs:

 Purpose: Given the (type-checked) connection of an instance
          array port, returns the connection for the element
          with the given index (0-based, in declaration order),
          per 1800-2017 23.3.3.

\*******************************************************************/

exprt verilog_typecheckt::instance_array_element_connection(
  const exprt &connection,
  const typet &port_type,
  const instance_array_dimst &dims,
  const mp_integer &number_of_elements,
  const mp_integer &element_index,
  const source_locationt &source_location)
{
  // 1800-2017 23.3.3: if the connection matches the port type,
  // it connects to every element of the array.
  if(instance_array_types_match(connection.type(), port_type))
    return connection;

  // Interface ports, and arrays thereof, are not split: the interface
  // instances that are connected are bound to every element.
  if(
    port_type.id() == ID_verilog_module_instance ||
    is_interface_array_type(port_type))
  {
    return connection;
  }

  // Unpacked array connections are split element-wise
  // (1800-2017 23.3.3.5): the outermost dimensions of the
  // connection must match the dimensions of the instance array,
  // and the leftmost element of the connection connects to the
  // leftmost instance.
  if(connection.type().id() == ID_array)
  {
    exprt result = connection;
    mp_integer remaining = element_index;

    for(std::size_t d = 0; d < dims.size(); d++)
    {
      if(
        result.type().id() != ID_array ||
        result.type().get(ID_C_verilog_type) != ID_verilog_unpacked_array)
      {
        throw errort().with_location(source_location)
          << "instance array connection has too few unpacked dimensions";
      }

      auto &array_type = to_verilog_array_type(result.type());

      if(array_type.size_int() != dims[d].size())
      {
        throw errort().with_location(source_location)
          << "instance array connection dimension has size "
          << array_type.size_int() << ", but the instance array has size "
          << dims[d].size();
      }

      // the position within this dimension, 0-based from the left
      mp_integer stride = 1;
      for(std::size_t d2 = d + 1; d2 < dims.size(); d2++)
        stride *= dims[d2].size();

      mp_integer position = remaining / stride;
      remaining %= stride;

      // The leftmost element of the connection connects to the
      // leftmost instance.
      mp_integer verilog_index =
        array_type.increasing()
          ? array_type.offset() + position
          : array_type.offset() + array_type.size_int() - 1 - position;

      result =
        verilog_bit_select_exprt{
          std::move(result),
          from_integer(
            verilog_index, verilog_lowering(verilog_integer_typet{})),
          array_type.element_type()}
          .with_source_location(source_location);
    }

    if(!instance_array_types_match(result.type(), port_type))
    {
      throw errort().with_location(source_location)
        << "instance array connection element does not match the port type";
    }

    return result;
  }

  // Vector connections are split bit-wise (1800-2017 23.3.3):
  // the width of the connection must be the width of the port
  // times the number of elements, and the most significant bits
  // connect to the leftmost instance.
  auto port_width = instance_array_vector_width(port_type);
  auto connection_width = instance_array_vector_width(connection.type());

  if(
    port_width.has_value() && connection_width.has_value() &&
    *connection_width == *port_width * number_of_elements)
  {
    // The significance of the element's most significant bit,
    // 0-based from the least significant bit of the connection.
    mp_integer msb_position =
      *connection_width - 1 - element_index * *port_width;

    // Map bit significance to a Verilog index, honouring the
    // declared range of the connection, if any.
    const mp_integer offset =
      string2integer(connection.type().get_string(ID_C_offset));
    const bool increasing = connection.type().get_bool(ID_C_increasing);

    auto verilog_index = [&](const mp_integer &significance)
    {
      return increasing ? offset + *connection_width - 1 - significance
                        : offset + significance;
    };

    if(*port_width == 1)
    {
      return verilog_bit_select_exprt{
        connection,
        from_integer(verilog_index(msb_position), integer_typet{}),
        bool_typet{}}
        .with_source_location(source_location);
    }
    else
    {
      mp_integer index1 = verilog_index(msb_position);
      mp_integer index2 = verilog_index(msb_position - *port_width + 1);

      if(index1 < index2)
        std::swap(index1, index2); // now index1 >= index2

      // Part-select expressions are unsigned.
      return verilog_non_indexed_part_select_exprt{
        connection,
        from_integer(index1, integer_typet{}),
        from_integer(index2, integer_typet{}),
        unsignedbv_typet{numeric_cast_v<std::size_t>(*port_width)}}
        .with_source_location(source_location);
    }
  }

  throw errort().with_location(source_location)
    << "cannot split the connection over the " << number_of_elements
    << " elements of the instance array";
}

/*******************************************************************\

Function: verilog_typecheckt::parameterize_instantiated_design_elements

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::parameterize_instantiated_design_elements(
  verilog_inst_builtint &inst)
{
  const irep_idt &inst_module = inst.module_base_name();

  for(auto &instance : inst.instances())
  {
    typecheck_builtin_port_connections(instance);

    // check built-in ones
    if(
      inst_module == ID_bufif0 || inst_module == ID_bufif1 ||
      inst_module == ID_notif0 || inst_module == ID_notif1)
    {
    }
    else if(
      inst_module == ID_nmos || inst_module == ID_pmos ||
      inst_module == ID_rnmos || inst_module == ID_rpmos)
    {
    }
    else if(
      inst_module == ID_and || inst_module == ID_nand || inst_module == ID_or ||
      inst_module == ID_nor || inst_module == ID_xor || inst_module == ID_xnor)
    {
      if(instance.connections().size() < 2)
      {
        throw errort().with_location(instance.source_location())
          << "Primitive gate " << inst_module
          << " expects at least two operands";
      }
    }
    else if(inst_module == ID_buf || inst_module == ID_not)
    {
      if(instance.connections().size() < 2)
      {
        throw errort().with_location(instance.source_location())
          << "Primitive gate " << inst_module
          << " expects at least two operands";
      }
    }
    else if(
      inst_module == "tranif0" || inst_module == "tranif1" ||
      inst_module == "rtranif1" || inst_module == "rtranif0")
    {
    }
    else if(inst_module == "tran" || inst_module == "rtran")
    {
    }
    else
    {
      throw errort().with_location(inst.source_location())
        << "Unknown primitive Verilog module " << inst_module;
    }
  }
}
