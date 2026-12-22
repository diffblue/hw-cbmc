/*******************************************************************\

Module: VHDL Type Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "vhdl_typecheck.h"
#include "vhdl_typecheck_class.h"

#include <util/arith_tools.h>
#include <util/symbol_table_base.h>

#include <verilog/verilog_types.h>

#include <algorithm>

irep_idt vhdl_typecheckt::to_lower(irep_idt src)
{
  // basic identifiers are case insensitive, extended identifiers
  // are not (IEEE 1076-2008 15.4.2, 15.4.3)
  return vhdl_parse_treet::itemt::to_lower(src);
}

std::optional<vhdl_typecheckt::declarationt>
vhdl_typecheckt::lookup(irep_idt name) const
{
  // IEEE 1076-2008 12.3: an inner declaration hides an outer homograph,
  // except that enumeration literals are overloadable: the literals of
  // all enclosing regions are visible, up to a declaration of the name
  // that is not a literal
  std::optional<declarationt> literals;

  for(auto s_it = scopes.rbegin(); s_it != scopes.rend(); s_it++)
  {
    auto d_it = s_it->declarations.find(name);
    if(d_it == s_it->declarations.end())
      continue;

    if(d_it->second.kind != declarationt::LITERALS)
      return literals.has_value() ? literals : std::optional{d_it->second};

    if(!literals.has_value())
      literals = d_it->second;
    else
      for(auto &literal : d_it->second.literals)
        literals->literals.push_back(literal);
  }

  return literals;
}

void vhdl_typecheckt::declare(
  irep_idt base_name,
  declarationt declaration,
  const source_locationt &source_location)
{
  auto lower_case_name = to_lower(base_name);
  auto &declarations = current_scope().declarations;
  auto d_it = declarations.find(lower_case_name);

  if(d_it == declarations.end())
  {
    declarations.emplace(lower_case_name, std::move(declaration));
    return;
  }

  // IEEE 1076-2008 5.2.2.1: enumeration literals may be overloaded
  if(
    d_it->second.kind == declarationt::LITERALS &&
    declaration.kind == declarationt::LITERALS)
  {
    for(auto &literal : declaration.literals)
      d_it->second.literals.push_back(std::move(literal));
    return;
  }

  throw errort{}.with_location(source_location)
    << "`" << base_name << "' is already declared";
}

std::optional<typet> vhdl_typecheckt::lookup_type(irep_idt name) const
{
  auto declaration = lookup(name);
  if(declaration.has_value() && declaration->kind == declarationt::TYPE)
    return declaration->type;
  else
    return {};
}

std::optional<exprt> vhdl_typecheckt::lookup_constant(irep_idt name) const
{
  auto declaration = lookup(name);
  if(declaration.has_value() && declaration->kind == declarationt::CONSTANT)
    return declaration->value;
  else
    return {};
}

const symbolt *vhdl_typecheckt::lookup_object(irep_idt name) const
{
  auto declaration = lookup(name);
  if(declaration.has_value() && declaration->kind == declarationt::OBJECT)
    return &symbol_table.lookup_ref(declaration->symbol);
  else
    return nullptr;
}

symbolt &vhdl_typecheckt::add_object(
  irep_idt base_name,
  const typet &type,
  const source_locationt &source_location)
{
  auto lower_case_name = to_lower(base_name);

  symbolt new_symbol;
  new_symbol.base_name = base_name;
  new_symbol.name =
    id2string(current_scope().prefix) + "." + id2string(lower_case_name);
  new_symbol.pretty_name = new_symbol.name;
  new_symbol.type = type;
  new_symbol.mode = ID_VHDL;
  new_symbol.module = module_symbol->name;
  new_symbol.location = source_location;

  declarationt declaration;
  declaration.kind = declarationt::OBJECT;
  declaration.symbol = new_symbol.name;
  declare(base_name, std::move(declaration), source_location);

  symbolt *symbol_ptr;
  if(symbol_table.move(new_symbol, symbol_ptr))
    throw errort{}.with_location(source_location)
      << "symbol `" << new_symbol.name << "' is already in the symbol table";

  return *symbol_ptr;
}

/// The predefined types of package STANDARD (IEEE 1076-2008 16.3),
/// which are visible in every design unit (13.2: use STD.STANDARD.all
/// is implicit).
void vhdl_typecheckt::add_predefined_types()
{
  auto add_type = [this](irep_idt name, typet type)
  {
    declarationt declaration;
    declaration.kind = declarationt::TYPE;
    declaration.type = std::move(type);
    declare(name, std::move(declaration), source_locationt::nil());
  };

  add_type("boolean", vhdl_boolean_type());
  add_type("bit", vhdl_bit_type());
  add_type("severity_level", vhdl_severity_level_type());
  add_type("integer", vhdl_integer_type());
  add_type("natural", vhdl_natural_type());
  add_type("positive", vhdl_positive_type());

  // the unconstrained array type; the range is set when constrained
  add_type("bit_vector", vhdl_unconstrained_array_type("bit_vector"));

  // the literals of boolean and severity_level, which may be
  // overloaded (IEEE 1076-2008 5.2.2.1); those of bit and std_ulogic
  // are character literals, which are not names
  auto add_literals = [this](const vhdl_enumeration_typet &type)
  {
    for(auto &element : type.elements())
    {
      declarationt declaration;
      declaration.kind = declarationt::LITERALS;
      declaration.literals.push_back(constant_exprt{element.id(), type});
      declare(element.id(), std::move(declaration), source_locationt::nil());
    }
  };

  add_literals(vhdl_boolean_type());
  add_literals(vhdl_severity_level_type());
}

/// The packages of the libraries STD and IEEE that are known. The types
/// of std_logic_1164 (IEEE 1164), numeric_std (IEEE 1076.3) and
/// std_logic_arith are declared; their functions and operators are
/// provided by typecheck_function_call and typecheck_numeric_binary,
/// gated on uses_package. The other packages have no supported
/// declarations, but may be named in use clauses.
void vhdl_typecheckt::add_ieee_packages()
{
  auto add_package = [this](
                       irep_idt library,
                       irep_idt name,
                       std::initializer_list<std::pair<irep_idt, typet>> types)
  {
    packaget package;
    package.library = library;
    package.name = name;

    for(auto &[type_name, type] : types)
    {
      declarationt declaration;
      declaration.kind = declarationt::TYPE;
      declaration.type = type;
      declaration.package = package.full_name();
      package.declarations.emplace(type_name, std::move(declaration));
    }

    packages.emplace(package.full_name(), std::move(package));
  };

  // IEEE 1076-2008 16.3: STANDARD has the predefined declarations,
  // which are in the root scope already
  add_package("std", "standard", {});
  {
    auto &standard = packages.at("std.standard");
    PRECONDITION(scopes.size() == 1);
    standard.declarations = scopes.front().declarations;
    for(auto &[name, declaration] : standard.declarations)
      declaration.package = standard.full_name();
  }

  // IEEE 1076-2008 16.4, 16.5
  add_package("std", "textio", {});
  add_package("std", "env", {});

  // IEEE 1164
  add_package(
    "ieee",
    "std_logic_1164",
    {{"std_ulogic", vhdl_std_ulogic_type()},
     {"std_logic", vhdl_std_logic_type()},
     {"std_ulogic_vector", vhdl_unconstrained_array_type("std_ulogic_vector")},
     {"std_logic_vector", vhdl_unconstrained_array_type("std_logic_vector")}});

  // IEEE 1076.3
  add_package(
    "ieee",
    "numeric_std",
    {{"unsigned", vhdl_unconstrained_array_type("unsigned")},
     {"signed", vhdl_unconstrained_array_type("signed")}});

  // the Synopsys packages
  add_package(
    "ieee",
    "std_logic_arith",
    {{"unsigned", vhdl_unconstrained_array_type("unsigned")},
     {"signed", vhdl_unconstrained_array_type("signed")}});

  for(auto name :
      {"std_logic_unsigned",
       "std_logic_signed",
       "std_logic_misc",
       "std_logic_textio",
       "numeric_std_unsigned",
       "numeric_bit",
       "numeric_bit_unsigned",
       "math_real",
       "math_complex",
       "fixed_float_types",
       "fixed_pkg",
       "float_pkg"})
    add_package("ieee", name, {});
}

const vhdl_typecheckt::packaget *
vhdl_typecheckt::find_package(irep_idt library, irep_idt name) const
{
  auto p_it = packages.find(id2string(library) + "." + id2string(name));
  if(p_it == packages.end())
    return nullptr;
  else
    return &p_it->second;
}

/// IEEE 1076-2008 13.2: a library clause makes the libraries visible
/// in the design unit that follows
void vhdl_typecheckt::typecheck_library_clause(
  const vhdl_parse_treet::itemt &item,
  contextt &context)
{
  for(auto &name : item.get_sub())
    context.libraries.insert(to_lower(
      to_symbol_expr(static_cast<const exprt &>(name)).get_identifier()));
}

/// The package denoted by library.package or by package. The library
/// must be visible (IEEE 1076-2008 13.2), and the package must have
/// been analysed (13.1).
const vhdl_typecheckt::packaget &
vhdl_typecheckt::package_of(const exprt &name, const contextt &context)
{
  if(name.id() == ID_member)
  {
    auto &member = to_member_expr(name);
    auto &library_name = member.compound();

    if(library_name.id() != ID_symbol)
      throw errort{}.with_location(name.source_location())
        << "expected a library name";

    auto library = to_lower(to_symbol_expr(library_name).get_identifier());
    irep_idt package = to_lower(member.get_component_name());

    if(context.libraries.count(library) == 0)
      throw errort{}.with_location(library_name.source_location())
        << "library `" << to_symbol_expr(library_name).get_identifier()
        << "' is not declared";

    auto package_ptr = find_package(library, package);

    if(package_ptr == nullptr)
    {
      if(library == "work")
        throw errort{}.with_location(name.source_location())
          << "package `" << member.get_component_name() << "' is not declared";
      else
        throw errort{}.with_location(name.source_location())
          << "library `" << library << "' has no package `"
          << member.get_component_name() << "'";
    }

    return *package_ptr;
  }
  else if(name.id() == ID_symbol)
  {
    // a package of one of the visible libraries
    auto package = to_lower(to_symbol_expr(name).get_identifier());

    for(auto &library : context.libraries)
    {
      auto package_ptr = find_package(library, package);
      if(package_ptr != nullptr)
        return *package_ptr;
    }

    throw errort{}.with_location(name.source_location())
      << "package `" << to_symbol_expr(name).get_identifier()
      << "' is not declared";
  }
  else
    throw errort{}.with_location(name.source_location())
      << "expected a package name";
}

/// IEEE 1076-2008 12.4: a use clause names library.package.all, which
/// makes all declarations of the package potentially visible, or
/// library.package.item, which makes only that item potentially
/// visible. library.all and library.package make the library units
/// or the package potentially visible, but not their declarations.
void vhdl_typecheckt::typecheck_use_clause(
  const vhdl_parse_treet::itemt &item,
  contextt &context)
{
  for(auto &name_irep : item.use_names())
  {
    auto &name = static_cast<const exprt &>(name_irep);

    if(name.id() == ID_all)
    {
      auto &prefix = to_unary_expr(name).op();

      if(prefix.id() == ID_symbol)
      {
        // library.all: the library units of the library become
        // potentially visible; package names are resolved against
        // the visible libraries in any case
        auto library = to_lower(to_symbol_expr(prefix).identifier());
        if(context.libraries.count(library) == 0)
          throw errort{}.with_location(prefix.source_location())
            << "library `" << to_symbol_expr(prefix).identifier()
            << "' is not declared";
      }
      else
      {
        auto &package = package_of(prefix, context);
        context.uses.push_back({&package, irep_idt{}});
      }
    }
    else if(name.id() == ID_member)
    {
      auto &member = to_member_expr(name);
      auto &prefix = member.compound();
      irep_idt component = to_lower(member.get_component_name());

      if(
        prefix.id() == ID_symbol &&
        context.libraries.count(
          to_lower(to_symbol_expr(prefix).get_identifier())) != 0)
      {
        // library.unit: the primary unit becomes potentially visible,
        // but not its declarations
        auto library = to_lower(to_symbol_expr(prefix).get_identifier());
        if(library == "work")
        {
          if(work_units.find(component) == work_units.end())
            throw errort{}.with_location(name.source_location())
              << "`" << member.get_component_name()
              << "' is not declared in library work";
        }
        else
          package_of(name, context);
        continue;
      }

      auto &package = package_of(prefix, context);

      // The declarations of the packages of the design file are known;
      // the functions of the IEEE packages are not declarations here,
      // and are gated on the package being used instead.
      if(
        package.library == "work" &&
        package.declarations.find(component) == package.declarations.end())
        throw errort{}.with_location(name.source_location())
          << "package `" << package.name << "' has no declaration `"
          << member.get_component_name() << "'";

      context.uses.push_back({&package, component});
    }
    else
      throw errort{}.with_location(name.source_location())
        << "expected a selected name in use clause";
  }
}

/// IEEE 1076-2008 12.4: a declaration made potentially visible by a
/// use clause, in the current scope. The same declaration may be made
/// potentially visible by several use clauses; homographs from
/// different packages are not made directly visible, unless they are
/// enumeration literals, which are overloadable.
void vhdl_typecheckt::use_declaration(irep_idt name, declarationt declaration)
{
  auto &declarations = current_scope().declarations;
  auto d_it = declarations.find(name);

  if(d_it == declarations.end())
  {
    declarations.emplace(name, std::move(declaration));
    return;
  }

  auto &existing = d_it->second;

  if(existing.kind == declarationt::HIDDEN)
    return;

  if(
    existing.kind == declarationt::LITERALS &&
    declaration.kind == declarationt::LITERALS)
  {
    // overloadable; a literal may have been made visible already
    for(auto &literal : declaration.literals)
      if(
        std::find(
          existing.literals.begin(), existing.literals.end(), literal) ==
        existing.literals.end())
        existing.literals.push_back(std::move(literal));
    return;
  }

  if(existing.package == declaration.package)
    return; // the same declaration

  declarationt hidden;
  hidden.kind = declarationt::HIDDEN;
  hidden.package = existing.package;
  hidden.other_package = declaration.package;
  existing = std::move(hidden);
}

void vhdl_typecheckt::apply_context(const contextt &context)
{
  current_context = context;
  packages_used.clear();

  for(auto &use : context.uses)
  {
    // the operators and functions of the IEEE packages
    packages_used.insert(use.package->name);

    if(use.item.empty())
    {
      for(auto &[name, declaration] : use.package->declarations)
        use_declaration(name, declaration);
    }
    else
    {
      auto d_it = use.package->declarations.find(use.item);
      if(d_it != use.package->declarations.end())
      {
        use_declaration(use.item, d_it->second);

        // IEEE 1076-2008 12.4: when the suffix denotes an enumeration
        // type, its literals are also potentially visible
        if(
          d_it->second.kind == declarationt::TYPE &&
          d_it->second.type.id() == ID_vhdl_enumeration)
        {
          for(auto &element :
              to_vhdl_enumeration_type(d_it->second.type).elements())
          {
            irep_idt literal = element.id();
            if(vhdl_enumeration_typet::is_character_literal(literal))
              continue;
            declarationt declaration;
            declaration.kind = declarationt::LITERALS;
            declaration.literals.push_back(
              constant_exprt{literal, d_it->second.type});
            declaration.package = d_it->second.package;
            use_declaration(to_lower(literal), std::move(declaration));
          }
        }
      }
    }
  }
}

bool vhdl_typecheckt::declared_in_unit(irep_idt lower_case_name) const
{
  auto declaration = lookup(lower_case_name);
  return declaration.has_value() && declaration->package.empty();
}

std::optional<vhdl_typecheckt::declarationt>
vhdl_typecheckt::lookup_selected_name(const exprt &expr)
{
  auto &member = to_member_expr(expr);
  auto &prefix = member.compound();
  irep_idt component = to_lower(member.get_component_name());
  const packaget *package = nullptr;

  if(prefix.id() == ID_symbol)
  {
    // package.item, when the package is in a visible library and the
    // name does not denote a declaration; IEEE 1076-2008 12.4 requires
    // "use library.all" for this, which is not enforced
    auto prefix_name = to_lower(to_symbol_expr(prefix).get_identifier());

    if(declared_in_unit(prefix_name))
      return {};

    for(auto &library : current_context.libraries)
    {
      package = find_package(library, prefix_name);
      if(package != nullptr)
        break;
    }

    if(package == nullptr)
      return {};
  }
  else if(prefix.id() == ID_member)
  {
    // library.package.item
    auto &inner = to_member_expr(prefix);
    if(inner.compound().id() != ID_symbol)
      return {};

    auto library = to_lower(to_symbol_expr(inner.compound()).get_identifier());

    if(
      declared_in_unit(library) ||
      current_context.libraries.count(library) == 0)
      return {};

    package = &package_of(prefix, current_context);
  }
  else
    return {};

  auto d_it = package->declarations.find(component);

  if(d_it == package->declarations.end())
  {
    if(package->library == "work")
      throw errort{}.with_location(expr.source_location())
        << "package `" << package->name << "' has no declaration `"
        << member.get_component_name() << "'";
    else
      throw errort{}.with_location(expr.source_location())
        << "`" << member.get_component_name() << "' of package "
        << package->full_name() << " is not supported yet";
  }

  return d_it->second;
}

/// IEEE 1076-2008 13.1: the design units of the design file are
/// analysed in file order, so that a unit may only refer to the units
/// before it. The primary units of library work have distinct names;
/// an architecture requires its entity, and a package body its package
/// (3.3.1, 4.8). The packages are type checked here; the entity named
/// by --top and its architecture afterwards.
void vhdl_typecheckt::typecheck_design_units()
{
  // the context clause of the next library unit
  std::vector<const vhdl_parse_treet::itemt *> context_items;

  auto resolve_context = [this, &context_items](contextt context)
  {
    for(auto item : context_items)
      if(item->is_library())
        typecheck_library_clause(*item, context);
      else
        typecheck_use_clause(*item, context);

    context_items.clear();
    return context;
  };

  for(auto &item : parse_tree.items)
  {
    if(item.is_library() || item.is_use())
    {
      context_items.push_back(&item);
      continue;
    }

    if(item.is_entity() || item.is_package())
    {
      // a primary unit
      auto name = item.get_identifier();
      auto kind =
        item.is_entity() ? design_unitt::ENTITY : design_unitt::PACKAGE;

      if(work_units.find(name) != work_units.end())
        throw errort{}.with_location(item.source_location())
          << (item.is_entity() ? "entity" : "package") << " `"
          << item.get_pretty_name() << "' is already declared";

      auto &unit = work_units[name];
      unit.kind = kind;
      unit.item = &item;
      unit.context = resolve_context(contextt{});

      if(item.is_package())
        typecheck_package(item, unit.context);
    }
    else if(item.is_architecture())
    {
      auto entity_name = item.get_entity_identifier();
      auto name = item.get_identifier();
      auto e_it = work_units.find(entity_name);

      if(e_it == work_units.end() || e_it->second.kind != design_unitt::ENTITY)
      {
        // is the entity declared later in the file?
        bool declared_later = false;
        for(auto &e : parse_tree.items)
          if(e.is_entity() && e.get_identifier() == entity_name)
            declared_later = true;

        if(declared_later)
          throw errort{}.with_location(item.source_location())
            << "architecture `" << item.get_pretty_name()
            << "' precedes the declaration of entity `"
            << vhdl_parse_treet::itemt::pretty_name(item.find(ID_entity))
            << "'";
        else
          throw errort{}.with_location(item.source_location())
            << "entity `"
            << vhdl_parse_treet::itemt::pretty_name(item.find(ID_entity))
            << "' is not declared";
      }

      auto &architectures = e_it->second.architectures;

      for(auto &a : architectures)
        if(a.item->get_identifier() == name)
          throw errort{}.with_location(item.source_location())
            << "architecture `" << item.get_pretty_name() << "' of `"
            << vhdl_parse_treet::itemt::pretty_name(item.find(ID_entity))
            << "' is already declared";

      // The entity and its architecture are one declarative region
      // (12.1), and the context clause of the entity also applies in
      // the architecture (13.1); the architecture's own context clause
      // is resolved within it.
      architectures.push_back(
        {design_unitt::ARCHITECTURE,
         &item,
         resolve_context(e_it->second.context),
         {}});
    }
    else if(item.is_package_body())
    {
      auto name = item.get_identifier();
      auto p_it = work_units.find(name);

      if(p_it == work_units.end() || p_it->second.kind != design_unitt::PACKAGE)
        throw errort{}.with_location(item.source_location())
          << "package `" << item.get_pretty_name() << "' is not declared";

      // the body is not type checked: subprograms are not supported yet
      resolve_context(p_it->second.context);
    }
    else
      throw errort{}.with_location(item.source_location())
        << "unexpected design unit " << item.get_item_type();
  }
}

void vhdl_typecheckt::typecheck_interface_list(
  const irept::subt &list,
  bool is_generic)
{
  for(auto &element_irep : list)
  {
    auto &element = to_vhdl_object_declaration(element_irep);
    auto type = typecheck_subtype_indication(element.subtype_indication());
    auto &init = element.initial_value();
    auto mode = element.mode();

    exprt init_value = nil_exprt{};
    if(init.is_not_nil())
    {
      init_value = convert_to(typecheck_expr(init), type);
      // IEEE 1076-2008 6.5.6.3: the constraint of a generic of an
      // unconstrained type comes from its default value
      if(is_unconstrained_array(type))
        type = init_value.type();
    }

    // The constraint of a port of an unconstrained type comes from the
    // port map of the instantiation (IEEE 1076-2008 6.5.6.3); there is
    // none for the top-level entity.
    if(is_unconstrained_array(type))
    {
      // the interface element has no location of its own
      auto &first_declarator =
        static_cast<const exprt &>(element.declarators().front());
      throw errort{}.with_location(first_declarator.source_location())
        << "type `" << vhdl_type_to_string(type) << "' requires a constraint";
    }

    if(init.is_nil() && !is_generic && mode != ID_input)
    {
      // IEEE 1076-2008 6.4.2.3: T'left, as for signals
      init_value = default_value(type);
    }

    for(auto &declarator_irep : element.declarators())
    {
      auto &declarator =
        to_symbol_expr(static_cast<const exprt &>(declarator_irep));
      auto base_name = declarator.identifier();
      auto &source_location = declarator.source_location();

      if(is_generic)
      {
        // Generics are constants. We only support the default value.
        if(init_value.is_nil())
          throw errort{}.with_location(source_location)
            << "generic `" << base_name << "' has no default value";

        declarationt declaration;
        declaration.kind = declarationt::CONSTANT;
        declaration.value = init_value;
        declare(base_name, std::move(declaration), source_location);
      }
      else
      {
        auto &symbol = add_object(base_name, type, source_location);
        // inout ports may be driven by the environment, and are
        // treated like inputs unless assigned
        symbol.is_input = mode == ID_input || mode == ID_inout;
        symbol.is_output =
          mode == ID_output || mode == ID_vhdl_buffer || mode == ID_inout;
        symbol.is_state_var = !symbol.is_input;
        symbol.value = init_value;

        // add to the ports of the module
        irep_idt direction = mode == ID_input   ? ID_input
                             : mode == ID_inout ? ID_inout
                                                : ID_output;
        module_typet::portt port{
          symbol.name, symbol.base_name, symbol.type, direction};
        port.add(ID_C_source_location) = source_location;
        to_module_type(module_symbol->type).ports().push_back(std::move(port));
      }
    }
  }
}

/// IEEE 1076-2008 3.2: an entity declaration consists of the generics,
/// the ports, the declarations and the statement part. The statements
/// are passive (3.2.4): concurrent assertions, passive processes and
/// passive procedure calls, none of which assigns a signal. The result
/// is the type checked statements.
exprt vhdl_typecheckt::typecheck_entity(const vhdl_parse_treet::itemt &entity)
{
  typecheck_interface_list(entity.generics(), true);
  typecheck_interface_list(entity.ports(), false);
  typecheck_declarations(entity.declarations(), region_kindt::ENTITY);

  in_entity_statement_part = true;
  auto body = typecheck_concurrent_statements(entity.body());
  in_entity_statement_part = false;

  return body;
}

std::string vhdl_typecheckt::region_kind_to_string(region_kindt kind)
{
  switch(kind)
  {
  case region_kindt::ENTITY:
    return "entity";
  case region_kindt::ARCHITECTURE:
    return "architecture";
  case region_kindt::PACKAGE:
    return "package";
  case region_kindt::PROCESS:
    return "process";
  }

  UNREACHABLE;
}

void vhdl_typecheckt::typecheck_declarations(
  const irept &decl,
  region_kindt region_kind)
{
  for(auto &d : decl.get_sub())
    typecheck_declaration(d, region_kind);
}

void vhdl_typecheckt::typecheck_declaration(
  const irept &decl_irep,
  region_kindt region_kind)
{
  auto &decl = static_cast<const exprt &>(decl_irep);
  auto &source_location = decl.source_location();

  if(
    decl.id() == ID_signal || decl.id() == ID_vhdl_variable ||
    decl.id() == ID_constant)
  {
    typecheck_object_declaration(to_vhdl_object_declaration(decl), region_kind);
  }
  else if(decl.id() == ID_vhdl_type_decl)
  {
    typecheck_type_declaration(to_vhdl_type_declaration(decl));
  }
  else if(decl.id() == ID_vhdl_subtype_decl)
  {
    typecheck_subtype_declaration(to_vhdl_type_declaration(decl));
  }
  else if(decl.id() == ID_component)
  {
    throw errort{}.with_location(source_location)
      << "component declarations are not supported yet";
  }
  else if(decl.id() == ID_vhdl_function || decl.id() == ID_vhdl_procedure)
  {
    throw errort{}.with_location(source_location)
      << "subprogram declarations are not supported yet";
  }
  else if(decl.id() == ID_alias)
  {
    throw errort{}.with_location(source_location)
      << "alias declarations are not supported yet";
  }
  else
    throw errort{}.with_location(source_location)
      << "unexpected declaration: " << decl.id();
}

void vhdl_typecheckt::typecheck_object_declaration(
  const vhdl_object_declarationt &decl,
  region_kindt region_kind)
{
  auto &source_location = decl.source_location();

  // IEEE 1076-2008 11.3: the declarative items of a process do not
  // include signal declarations
  if(decl.id() == ID_signal && region_kind == region_kindt::PROCESS)
    throw errort{}.with_location(source_location)
      << "signal declarations are not allowed in a process";

  if(decl.id() == ID_vhdl_variable)
  {
    // IEEE 1076-2008 6.4.2.4: variables declared immediately within
    // entity declarations, architecture bodies, block statements,
    // generate statements and packages are shared variables; those
    // declared within subprograms and processes are not.
    if(region_kind == region_kindt::PROCESS)
    {
      if(decl.is_shared())
        throw errort{}.with_location(source_location)
          << "shared variable declarations are not allowed in a process";
    }
    else if(!decl.is_shared())
    {
      throw errort{}.with_location(source_location)
        << "a variable declared in "
        << (region_kind == region_kindt::PACKAGE ? "a " : "an ")
        << region_kind_to_string(region_kind) << " must be a shared variable";
    }
  }

  auto type = typecheck_subtype_indication(decl.subtype_indication());
  auto &init = decl.initial_value();

  exprt init_value;

  if(init.is_nil() && decl.id() == ID_constant)
    throw errort{}.with_location(source_location)
      << "constant declaration requires a value";

  // IEEE 1076-2008 6.4.2.3, 6.4.2.4: the subtype indication of a signal
  // or variable declaration denotes a constrained subtype; unlike for
  // constants, the initial value does not supply the constraint
  if(decl.id() != ID_constant && is_unconstrained_array(type))
    throw errort{}.with_location(source_location)
      << "type `" << vhdl_type_to_string(type) << "' requires a constraint";

  if(init.is_not_nil())
  {
    init_value = convert_to(typecheck_expr(init), type);

    // IEEE 1076-2008 6.4.2.2: the constraint of a constant of an
    // unconstrained type comes from its value
    if(is_unconstrained_array(type))
      type = init_value.type();
  }
  else
    init_value = default_value(type);

  for(auto &declarator_irep : decl.declarators())
  {
    auto &declarator =
      to_symbol_expr(static_cast<const exprt &>(declarator_irep));
    auto base_name = declarator.identifier();
    auto &source_location = declarator.source_location();

    if(decl.id() == ID_constant)
    {
      declarationt declaration;
      declaration.kind = declarationt::CONSTANT;
      declaration.value = init_value;
      declare(base_name, std::move(declaration), source_location);
    }
    else
    {
      // IEEE 1076-2008 6.4.2.4: the base type of a shared variable is a
      // protected type. There are no protected types yet.
      if(decl.id() == ID_vhdl_variable && decl.is_shared())
        throw errort{}.with_location(source_location)
          << "shared variable `" << base_name
          << "' must be of a protected type";

      auto &symbol = add_object(base_name, type, source_location);
      symbol.is_state_var = true;
      symbol.value = init_value;
      // Variables are marked as auxiliary; this distinguishes them
      // from signals, which matters for assignments within a process.
      symbol.is_auxiliary = decl.id() == ID_vhdl_variable;
    }
  }
}

void vhdl_typecheckt::typecheck_type_declaration(
  const vhdl_type_declarationt &decl)
{
  auto &name = decl.name();
  auto base_name = name.identifier();
  auto lower_case_name = to_lower(base_name);

  auto type = typecheck_type(decl.definition());

  // a type definition yields a new type, named after the declaration;
  // a subtype indication yields a subtype
  if(decl.definition().id() == ID_vhdl_subtype_indication)
    static_cast<vhdl_typet &>(type).set_name(lower_case_name);
  else
  {
    type.set(ID_identifier, lower_case_name);
    type.set(ID_vhdl_base_type, lower_case_name);
  }

  if(type.id() == ID_vhdl_enumeration)
  {
    // the literals that are identifiers become constants of the type;
    // they may be overloaded (IEEE 1076-2008 5.2.2.1). Character
    // literals are not names, and are found through the type.
    for(auto &element : to_vhdl_enumeration_type(type).elements())
    {
      irep_idt literal = element.id();
      if(vhdl_enumeration_typet::is_character_literal(literal))
        continue;
      declarationt declaration;
      declaration.kind = declarationt::LITERALS;
      declaration.literals.push_back(constant_exprt{literal, type});
      declare(literal, std::move(declaration), name.source_location());
    }
  }

  declarationt declaration;
  declaration.kind = declarationt::TYPE;
  declaration.type = std::move(type);
  declare(base_name, std::move(declaration), name.source_location());
}

void vhdl_typecheckt::typecheck_subtype_declaration(
  const vhdl_type_declarationt &decl)
{
  auto &name = decl.name();
  auto base_name = name.identifier();

  auto type = typecheck_subtype_indication(decl.definition());
  static_cast<vhdl_typet &>(type).set_name(to_lower(base_name));

  declarationt declaration;
  declaration.kind = declarationt::TYPE;
  declaration.type = std::move(type);
  declare(base_name, std::move(declaration), name.source_location());
}

exprt vhdl_typecheckt::typecheck_concurrent_statements(const irept &body)
{
  exprt result(ID_body);

  for(auto &statement : body.get_sub())
    result.add_to_operands(
      typecheck_concurrent_statement(static_cast<const exprt &>(statement)));

  return result;
}

void vhdl_typecheckt::declare_label(
  irep_idt label,
  const source_locationt &source_location)
{
  if(label.empty())
    return;

  declarationt declaration;
  declaration.kind = declarationt::LABEL;
  declare(label, std::move(declaration), source_location);
}

exprt vhdl_typecheckt::typecheck_concurrent_statement(exprt statement)
{
  // IEEE 1076-2008 12.1: the label of a concurrent statement is
  // declared in the enclosing declarative region
  declare_label(
    to_vhdl_statement(statement).label(), statement.source_location());

  if(statement.id() == ID_process)
  {
    return typecheck_process(std::move(statement));
  }
  else if(statement.id() == ID_assert)
  {
    return typecheck_assert(std::move(statement));
  }
  else if(statement.id() == ID_vhdl_signal_assign)
  {
    return typecheck_assign(std::move(statement), true);
  }
  else if(statement.id() == ID_vhdl_selected_assign)
  {
    return typecheck_selected_assign(std::move(statement), true);
  }
  else if(statement.id() == ID_inst)
  {
    throw errort{}.with_location(statement.source_location())
      << "component instantiation is not supported yet";
  }
  else if(statement.id() == ID_generate_if || statement.id() == ID_generate_for)
  {
    throw errort{}.with_location(statement.source_location())
      << "generate statements are not supported yet";
  }
  else
    throw errort{}.with_location(statement.source_location())
      << "unexpected concurrent statement: " << statement.id();
}

exprt vhdl_typecheckt::typecheck_process(exprt expr)
{
  auto &process = to_vhdl_process(expr);

  // the declarations are scoped to the process
  auto label = process.label();
  irep_idt prefix =
    id2string(current_scope().prefix) + "." +
    (label.empty() ? "process#" + std::to_string(++process_counter)
                   : id2string(to_lower(label)));

  push_scope(prefix);

  // IEEE 1076-2008 11.3: the sensitivity list is `all', or a list of
  // static signal names. The parser gives the list of names as the
  // sub of a nil irep; nil without names is a process without a
  // sensitivity list. The list precedes the declarations of the
  // process, which are therefore not visible in it (12.3).
  auto &sensitivity = process.sensitivity();

  if(sensitivity.id() != ID_all && !sensitivity.get_sub().empty())
  {
    exprt new_sensitivity{ID_vhdl_sensitivity};
    for(auto &name : sensitivity.get_sub())
    {
      auto typed = typecheck_sensitivity_name(static_cast<const exprt &>(name));
      new_sensitivity.move_to_sub(typed);
    }
    sensitivity = std::move(new_sensitivity);
  }

  typecheck_declarations(process.declarations(), region_kindt::PROCESS);

  // the body
  process.body() = typecheck_code(std::move(process.body()));

  pop_scope();

  return std::move(process);
}

/// IEEE 1076-2008 11.3: "each signal name in the sensitivity list
/// shall be a static signal name", i.e., per 8.1, a name that denotes
/// a signal or port, possibly with indexed, slice and selected parts
/// whose indices are static. Constants, variables and expressions are
/// rejected.
exprt vhdl_typecheckt::typecheck_sensitivity_name(const exprt &name)
{
  auto &source_location = name.source_location();

  // the object the name refers to, before type checking
  const exprt *root = &name;
  while(root->id() == ID_vhdl_indexed || root->id() == ID_vhdl_slice ||
        root->id() == ID_member)
    root = &root->operands().front();

  // this reports undeclared names
  auto typed = typecheck_expr(name);

  if(root->id() == ID_symbol)
  {
    auto identifier = to_symbol_expr(*root).get_identifier();
    auto declaration = lookup(to_lower(identifier));
    // a type or a label would have been rejected by typecheck_expr
    PRECONDITION(declaration.has_value());

    if(declaration->kind == declarationt::CONSTANT)
      throw errort{}.with_location(source_location)
        << "sensitivity list requires a signal, got constant `" << identifier
        << "'";
    else if(
      declaration->kind == declarationt::OBJECT &&
      symbol_table.lookup_ref(declaration->symbol).is_auxiliary)
      throw errort{}.with_location(source_location)
        << "sensitivity list requires a signal, got variable `" << identifier
        << "'";
  }

  // IEEE 1076-2008 8.1: the indices of a static name are static;
  // slices have static ranges already
  const exprt *base = &typed;
  while(base->id() == ID_index || base->id() == ID_vhdl_slice ||
        base->id() == ID_member)
  {
    if(
      base->id() == ID_index &&
      !constant_value(to_binary_expr(*base).rhs()).has_value())
      throw errort{}.with_location(source_location)
        << "sensitivity list requires a static signal name";

    base = &base->operands().front();
  }

  // the root is a signal when it is a non-auxiliary symbol
  if(base->id() != ID_symbol || ns.lookup(to_symbol_expr(*base)).is_auxiliary)
    throw errort{}.with_location(source_location)
      << "sensitivity list requires a static signal name";

  return typed;
}

codet vhdl_typecheckt::typecheck_code(exprt statement)
{
  // IEEE 1076-2008 12.1: the label of a sequential statement is
  // declared in the declarative region of the enclosing process, so
  // two statements with the same label are an error. The body of a
  // for loop is unrolled in a scope of its own, which is where the
  // labels of its statements go.
  declare_label(
    to_vhdl_statement(statement).label(), statement.source_location());

  if(statement.id() == ID_block)
    return typecheck_block(std::move(statement));
  else if(statement.id() == ID_assert)
    return typecheck_assert(std::move(statement));
  else if(statement.id() == ID_assign)
    return typecheck_assign(std::move(statement), false);
  else if(statement.id() == ID_vhdl_signal_assign)
    return typecheck_assign(std::move(statement), true);
  else if(statement.id() == ID_vhdl_selected_assign)
    return typecheck_selected_assign(
      std::move(statement),
      !to_vhdl_selected_assign(statement).is_variable_assignment());
  else if(statement.id() == ID_ifthenelse)
    return typecheck_if(std::move(statement));
  else if(statement.id() == ID_switch_case)
    return typecheck_case(std::move(statement));
  else if(statement.id() == ID_for)
    return typecheck_for(std::move(statement));
  else if(statement.id() == ID_skip)
    return code_skipt{};
  else if(statement.id() == ID_vhdl_report)
  {
    // IEEE 1076-2008 10.4: no effect on the hardware; the severity
    // expression is of type severity_level
    typecheck_severity(
      static_cast<const exprt &>(statement.find(ID_vhdl_severity)));
    return code_skipt{};
  }
  else if(statement.id() == ID_wait)
    throw errort{}.with_location(statement.source_location())
      << "wait statements are not supported";
  else if(
    statement.id() == ID_while || statement.id() == ID_vhdl_exit ||
    statement.id() == ID_vhdl_next)
    throw errort{}.with_location(statement.source_location())
      << statement.id() << " statements are not supported yet";
  else if(statement.id() == ID_function_call)
    throw errort{}.with_location(statement.source_location())
      << "procedure calls are not supported yet";
  else if(statement.id() == ID_return)
    throw errort{}.with_location(statement.source_location())
      << "return statement outside of a subprogram";
  else
    throw errort{}.with_location(statement.source_location())
      << "unexpected statement: " << statement.id();
}

codet vhdl_typecheckt::typecheck_block(exprt block)
{
  code_blockt result;
  result.add_source_location() = block.source_location();

  for(auto &statement : block.operands())
    result.add(typecheck_code(std::move(statement)));

  return std::move(result);
}

/// IEEE 1076-2008 9.2.9: a condition is a boolean expression, or, with
/// the implicit condition operator ??, an expression of type bit or
/// std_ulogic, where '1' is true
exprt vhdl_typecheckt::typecheck_condition(exprt expr)
{
  auto result = typecheck_expr(std::move(expr));

  if(is_vhdl_scalar_bit_type(result.type()))
    return typecast_exprt{std::move(result), vhdl_boolean_type()};
  else
    return convert_to(std::move(result), vhdl_boolean_type());
}

/// IEEE 1076-2008 10.3: the expression of a severity clause "shall be
/// of the predefined type SEVERITY_LEVEL"
void vhdl_typecheckt::typecheck_severity(const exprt &severity)
{
  if(severity.is_not_nil())
    convert_to(typecheck_expr(severity), vhdl_severity_level_type());
}

codet vhdl_typecheckt::typecheck_assert(exprt expr)
{
  auto &assertion = to_vhdl_assert(expr);
  auto condition = typecheck_condition(assertion.condition());

  // The report is an expression of type string; we only support
  // string literals.
  auto &report = assertion.report();

  if(
    report.is_not_nil() &&
    (report.id() != ID_constant || report.type().id() != ID_string))
    throw errort{}.with_location(report.source_location())
      << "only string literals are supported in report clauses";

  // IEEE 1076-2008 10.3: the severity expression is of type
  // severity_level; the synthesis ignores it
  typecheck_severity(assertion.severity());

  vhdl_code_assertt result{std::move(condition), assertion.label(), report};
  result.add_source_location() = assertion.source_location();
  return std::move(result);
}

codet vhdl_typecheckt::typecheck_assign(exprt assignment, bool is_signal)
{
  auto &binary = to_binary_expr(assignment);
  auto target = typecheck_expr(binary.lhs());

  // the target must be an object of the right class
  // the object is operand 0 of these
  exprt base = target;
  while(base.id() == ID_index || base.id() == ID_vhdl_slice ||
        base.id() == ID_member)
    base = base.operands().front();

  if(base.id() != ID_symbol)
    throw errort{}.with_location(target.source_location())
      << "assignment target must be a signal or a variable";

  auto &symbol = ns.lookup(to_symbol_expr(base));
  bool target_is_signal = !symbol.is_auxiliary;

  if(symbol.is_input && !symbol.is_output)
    throw errort{}.with_location(target.source_location())
      << "cannot assign to input port `" << symbol.base_name << "'";

  if(is_signal && !target_is_signal)
    throw errort{}.with_location(target.source_location())
      << "signal assignment to variable `" << symbol.base_name << "'";

  // IEEE 1076-2008 3.2.4: the statements of an entity are passive,
  // i.e., there is no signal assignment, directly or in a process (11.3)
  if(is_signal && in_entity_statement_part)
    throw errort{}.with_location(assignment.source_location())
      << "signal assignment in an entity statement part; "
      << "entity statements must be passive";

  if(!is_signal && target_is_signal)
    throw errort{}.with_location(target.source_location())
      << "variable assignment to signal `" << symbol.base_name << "'";

  // The value is an expression, or a conditional, i.e., nested if
  // expressions with a nil else branch when there is none, for the
  // VHDL-2008 conditional assignment.
  auto convert_value = [this, &target](exprt value) -> exprt
  {
    std::function<exprt(exprt)> rec = [&](exprt v) -> exprt
    {
      if(v.id() == ID_if)
      {
        auto &if_expr = to_if_expr(v);
        if_expr.cond() = typecheck_condition(if_expr.cond());
        if_expr.true_case() = rec(if_expr.true_case());
        if(if_expr.false_case().is_not_nil())
          if_expr.false_case() = rec(if_expr.false_case());
        if_expr.type() = target.type();
        return std::move(if_expr);
      }
      else if(v.is_nil())
        return v; // unaffected
      else
        return convert_to(typecheck_expr(v), target.type());
    };
    return rec(std::move(value));
  };

  auto value = convert_value(binary.rhs());

  vhdl_code_assignt result{is_signal, std::move(target), std::move(value)};
  result.add_source_location() = assignment.source_location();
  return std::move(result);
}

/// IEEE 1076-2008 5.2.2.1: the position number of a static value of a
/// discrete type; for an array of an enumeration type, the number given
/// by the positions of the elements. This is used to compare choices.
std::optional<mp_integer>
vhdl_typecheckt::position_number(const exprt &expr) const
{
  auto &type = expr.type();

  if(type.id() == ID_vhdl_enumeration)
  {
    if(!expr.is_constant())
      return {};
    auto position = to_vhdl_enumeration_type(type).position(
      to_constant_expr(expr).get_value());
    if(!position.has_value())
      return {};
    return mp_integer(*position);
  }
  else if(type.id() == ID_vhdl_integer)
  {
    return constant_value(expr);
  }
  else if(type.id() == ID_vhdl_array && expr.id() == ID_array)
  {
    auto element_values =
      number_of_values(to_vhdl_array_type(type).element_type());
    if(!element_values.has_value())
      return {};

    // the elements are given from the left
    mp_integer result = 0;
    for(auto &element : expr.operands())
    {
      auto position = position_number(element);
      if(!position.has_value())
        return {};
      result = result * *element_values + *position;
    }
    return result;
  }
  else
    return {};
}

/// The number of values of a type, if known. std_ulogic has nine
/// values, of which we model two; a case statement on std_ulogic
/// requires an others choice, as in VHDL.
std::optional<mp_integer> vhdl_typecheckt::number_of_values(const typet &type)
{
  if(type.id() == ID_vhdl_enumeration)
    return to_vhdl_enumeration_type(type).elements().size();
  else if(type.id() == ID_vhdl_integer)
    return to_vhdl_integer_type(type).range().length();
  else if(
    type.id() == ID_vhdl_array && to_vhdl_array_type(type).is_constrained())
  {
    auto &array_type = to_vhdl_array_type(type);
    auto element_values = number_of_values(array_type.element_type());
    if(!element_values.has_value())
      return {};
    return power(*element_values, array_type.length());
  }
  else
    return {};
}

/// a value of the given type, for messages
std::string
vhdl_typecheckt::value_to_string(const mp_integer &value, const typet &type)
{
  if(type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(type);
    return id2string(
      enumeration_type.literal(numeric_cast_v<std::size_t>(value)));
  }
  else if(type.id() == ID_vhdl_array)
  {
    auto &array_type = to_vhdl_array_type(type);
    auto element_values = number_of_values(array_type.element_type());
    auto &element_type = to_vhdl_enumeration_type(array_type.element_type());
    auto length = numeric_cast_v<std::size_t>(array_type.length());

    std::string result(length, ' ');
    mp_integer remaining = value;
    for(std::size_t i = length; i > 0; i--)
    {
      auto digit = remaining % *element_values;
      remaining /= *element_values;
      // the character of the literal, without its quotes
      result[i - 1] =
        id2string(element_type.literal(numeric_cast_v<std::size_t>(digit)))[1];
    }
    return '"' + result + '"';
  }
  else
    return integer2string(value);
}

/// The condition for the given choices of one alternative, as used in
/// case statements and selected signal assignments. The values
/// covered are added to \p choices.
exprt vhdl_typecheckt::case_condition(
  const exprt &selector,
  const irept::subt &choice_list,
  choicest &choices)
{
  exprt::operandst disjuncts;

  for(auto &choice_irep : choice_list)
  {
    auto &choice = static_cast<const exprt &>(choice_irep);

    if(choice.id() == ID_vhdl_others)
    {
      // IEEE 1076-2008 10.9: the only choice of the last alternative
      if(choice_list.size() != 1)
        throw errort{}.with_location(choice.source_location())
          << "others must be the only choice of the alternative";

      choices.others = true;
      return true_exprt{};
    }
    else if(choice.id() == ID_range)
    {
      // IEEE 1076-2008 10.9: the bounds are locally static, and of the
      // type of the expression
      auto &range_expr = to_vhdl_range_expr(choice);
      auto left = case_choice_value(range_expr.left(), selector.type());
      auto right = case_choice_value(range_expr.right(), selector.type());
      auto direction = to_vhdl_direction(range_expr.direction());
      vhdl_ranget range{left.second, right.second, direction};

      // a null range covers nothing
      if(range.length() != 0)
        choices.intervals.push_back(
          {range.low(), range.high(), choice.source_location()});

      auto &low = direction == vhdl_directiont::TO ? left.first : right.first;
      auto &high = direction == vhdl_directiont::TO ? right.first : left.first;

      disjuncts.push_back(and_exprt{
        binary_relation_exprt{low, ID_le, selector},
        binary_relation_exprt{selector, ID_le, high}});
    }
    else
    {
      auto value = case_choice_value(choice, selector.type());

      choices.intervals.push_back(
        {value.second, value.second, choice.source_location()});

      disjuncts.push_back(equal_exprt{selector, std::move(value.first)});
    }
  }

  return disjunction(disjuncts);
}

/// IEEE 1076-2008 10.9: a choice, or the bound of a range choice, of a
/// case statement or selected assignment. It is of the type of the
/// expression, which is checked before the value is folded, and it is
/// locally static. Returns the typed choice and its position number.
std::pair<exprt, mp_integer>
vhdl_typecheckt::case_choice_value(const exprt &choice, const typet &type)
{
  // convert_to checks the type of the choice against the type of the
  // expression, and gives literals that type
  auto value = convert_to(typecheck_expr(choice), type);
  auto position = position_number(value);

  if(!position.has_value())
    throw errort{}.with_location(choice.source_location())
      << "case choice must be a static expression";

  return {std::move(value), std::move(*position)};
}

/// IEEE 1076-2008 10.9: each value of the type of the selector is
/// covered by exactly one choice, or there is an others choice
void vhdl_typecheckt::check_choices(
  choicest &choices,
  const typet &type,
  const source_locationt &source_location)
{
  auto &intervals = choices.intervals;

  std::sort(
    intervals.begin(),
    intervals.end(),
    [](const choicest::intervalt &a, const choicest::intervalt &b)
    { return a.low < b.low; });

  mp_integer covered = 0;

  for(std::size_t i = 0; i < intervals.size(); i++)
  {
    if(i > 0 && intervals[i].low <= intervals[i - 1].high)
      throw errort{}.with_location(intervals[i].source_location)
        << "the choice " << value_to_string(intervals[i].low, type)
        << " is given more than once";

    covered += intervals[i].high - intervals[i].low + 1;
  }

  if(choices.others)
    return;

  auto values = number_of_values(type);

  if(!values.has_value() || covered != *values)
    throw errort{}.with_location(source_location)
      << "the choices do not cover all values of " << vhdl_type_to_string(type)
      << "; add an others choice";
}

/// The conditions for the alternatives of a case statement or selected
/// assignment (IEEE 1076-2008 10.9). The choices must be static, and
/// cover each value of the subtype of the selector exactly once;
/// others, if present, is the last alternative. As the choices are
/// complete, the last alternative is the remaining case, and gets the
/// condition true.
std::vector<exprt> vhdl_typecheckt::case_conditions(
  const exprt &selector,
  const irept::subt &alternatives,
  const source_locationt &source_location)
{
  if(is_vhdl_universal_type(selector.type()))
    throw errort{}.with_location(selector.source_location())
      << "cannot determine the type of the selector";

  // IEEE 1076-2008 10.9: the expression is of a discrete type, or of a
  // one-dimensional array type whose element base type is a character
  // type; this excludes records and arrays of, e.g., integers
  if(
    !is_vhdl_discrete_type(selector.type()) &&
    !is_vhdl_character_array_type(selector.type()))
    throw errort{}.with_location(selector.source_location())
      << "case expression requires a discrete type or a one-dimensional "
         "character array type, got "
      << vhdl_type_to_string(selector.type());

  choicest choices;
  std::vector<exprt> conditions;
  conditions.reserve(alternatives.size());

  for(std::size_t i = 0; i < alternatives.size(); i++)
  {
    auto &alternative = to_vhdl_case_alternative(alternatives[i]);
    bool others_seen = choices.others;

    conditions.push_back(
      case_condition(selector, alternative.choices(), choices));

    if(choices.others && !others_seen && i + 1 != alternatives.size())
      throw errort{}.with_location(alternative.source_location())
        << "others must be the last alternative";
  }

  check_choices(choices, selector.type(), source_location);

  if(!conditions.empty())
    conditions.back() = true_exprt{};

  return conditions;
}

codet vhdl_typecheckt::typecheck_selected_assign(
  exprt assignment,
  bool is_signal)
{
  // We turn this into nested if statements.
  auto &selected_assignment = to_vhdl_selected_assign(assignment);
  auto selector = typecheck_expr(selected_assignment.selector());
  auto &alternatives = selected_assignment.alternatives();
  auto conditions =
    case_conditions(selector, alternatives, assignment.source_location());

  // we go backwards, starting from the last alternative
  codet result = code_skipt{};

  for(std::size_t i = alternatives.size(); i > 0; i--)
  {
    auto &alternative = to_vhdl_case_alternative(alternatives[i - 1]);

    // the assignment of the value of this alternative
    exprt plain_assignment(is_signal ? ID_vhdl_signal_assign : ID_assign);
    plain_assignment.add_source_location() = alternative.source_location();
    plain_assignment.add_to_operands(
      exprt{selected_assignment.target()}, exprt{alternative.body()});
    auto assignment_code = typecheck_assign(plain_assignment, is_signal);

    if(conditions[i - 1] == true) // the last alternative
      result = std::move(assignment_code);
    else
      result = code_ifthenelset{
        std::move(conditions[i - 1]),
        std::move(assignment_code),
        std::move(result)};
  }

  result.add_source_location() = assignment.source_location();
  return result;
}

codet vhdl_typecheckt::typecheck_if(exprt if_statement)
{
  auto &operands = if_statement.operands();
  DATA_INVARIANT(operands.size() == 3, "if statements have three operands");

  auto condition = typecheck_condition(operands[0]);
  auto then_case = typecheck_code(operands[1]);

  code_ifthenelset result{std::move(condition), std::move(then_case)};
  result.add_source_location() = if_statement.source_location();

  if(operands[2].is_not_nil())
    result.else_case() = typecheck_code(operands[2]);

  return std::move(result);
}

codet vhdl_typecheckt::typecheck_case(exprt expr)
{
  // We turn this into nested if statements.
  auto &case_statement = to_vhdl_case_statement(expr);
  auto selector = typecheck_expr(case_statement.selector());
  auto &alternatives = case_statement.alternatives();
  auto conditions =
    case_conditions(selector, alternatives, case_statement.source_location());

  // we go backwards, starting from the last alternative
  codet result = code_skipt{};

  for(std::size_t i = alternatives.size(); i > 0; i--)
  {
    auto &alternative = to_vhdl_case_alternative(alternatives[i - 1]);
    auto body = typecheck_code(alternative.body());

    if(conditions[i - 1] == true) // the last alternative
      result = std::move(body);
    else
    {
      code_ifthenelset if_code{
        std::move(conditions[i - 1]), std::move(body), std::move(result)};
      if_code.add_source_location() = alternative.source_location();
      result = std::move(if_code);
    }
  }

  result.add_source_location() = case_statement.source_location();
  return result;
}

codet vhdl_typecheckt::typecheck_for(exprt expr)
{
  auto &for_statement = to_vhdl_for_statement(expr);

  // The loop is unrolled; the loop variable is a constant in each copy.
  auto range = typecheck_range(for_statement.range());
  auto lower_case_name = to_lower(for_statement.loop_variable().identifier());

  if(range.length() > 10000)
    throw errort{}.with_location(for_statement.source_location())
      << "loop range too large";

  code_blockt result;
  result.add_source_location() = for_statement.source_location();

  // IEEE 1076-2008 10.10: a null range executes zero times
  if(range.length() == 0)
    return std::move(result);

  auto &body = for_statement.body();

  for(mp_integer i = range.left;;
      i += (range.direction == vhdl_directiont::TO ? 1 : -1))
  {
    push_scope(current_scope().prefix);
    declarationt loop_constant;
    loop_constant.kind = declarationt::CONSTANT;
    loop_constant.value = vhdl_integer_constant(i, vhdl_integer_type());
    declare(
      lower_case_name,
      std::move(loop_constant),
      for_statement.source_location());
    result.add(typecheck_code(body));
    pop_scope();

    if(i == range.right)
      break;
  }

  return std::move(result);
}

void vhdl_typecheckt::typecheck_architecture(
  const design_unitt &entity,
  const design_unitt &architecture)
{
  auto &item = *architecture.item;
  PRECONDITION(entity.kind == design_unitt::ENTITY);
  PRECONDITION(architecture.kind == design_unitt::ARCHITECTURE);

  // create the module symbol

  symbolt symbol;

  symbol.mode = ID_VHDL;
  symbol.name = "vhdl::" + id2string(module_name);
  symbol.type = module_typet{};
  symbol.base_name = module_name;
  symbol.pretty_name = module_name;
  symbol.module = symbol.name;
  symbol.location = item.source_location();

  symbolt *new_symbol;

  if(symbol_table.move(symbol, new_symbol))
    throw errort{}.with_location(item.source_location())
      << "duplicate definition of module " << symbol.base_name;

  module_symbol = new_symbol;

  // The declarations made potentially visible by the use clauses, the
  // entity, and the architecture are in nested declarative regions, so
  // that an inner declaration hides an outer one (IEEE 1076-2008 12.3,
  // 12.4). The context of the architecture includes that of the entity.
  push_scope(module_symbol->name);
  apply_context(architecture.context);

  push_scope(module_symbol->name);
  // IEEE 1076-2008 3.2.4: the statements of the entity are part of
  // every architecture of the entity
  auto body = typecheck_entity(*entity.item);

  // now the architecture
  push_scope(module_symbol->name);

  typecheck_declarations(item.declarations(), region_kindt::ARCHITECTURE);

  auto architecture_body = typecheck_concurrent_statements(item.body());

  for(auto &statement : architecture_body.operands())
    body.add_to_operands(std::move(statement));

  pop_scope();
  pop_scope();
  pop_scope();

  new_symbol->value.id(ID_module);
  new_symbol->value.add(ID_body) = std::move(body);
}

/// We only support constants, types and subtypes in packages. The
/// package is type checked in its own declarative region, with its
/// context clause; its declarations are recorded for use clauses and
/// selected names (IEEE 1076-2008 12.4, 8.3).
void vhdl_typecheckt::typecheck_package(
  const vhdl_parse_treet::itemt &package,
  const contextt &context)
{
  push_scope(irep_idt{});
  apply_context(context);
  push_scope(irep_idt{});

  for(auto &d : package.declarations().get_sub())
  {
    if(
      d.id() == ID_constant || d.id() == ID_vhdl_type_decl ||
      d.id() == ID_vhdl_subtype_decl)
    {
      typecheck_declaration(d, region_kindt::PACKAGE);
    }
    else if(d.id() == ID_vhdl_function || d.id() == ID_vhdl_procedure)
    {
      // ignored, as they cannot be called yet
    }
    else
      throw errort{}.with_location(
        static_cast<const exprt &>(d).source_location())
        << "unsupported package declaration: " << d.id();
  }

  packaget result;
  result.library = "work";
  result.name = package.get_identifier();
  result.source_location = package.source_location();
  result.declarations = std::move(current_scope().declarations);

  for(auto &[name, declaration] : result.declarations)
    declaration.package = result.full_name();

  pop_scope();
  pop_scope();

  packages[result.full_name()] = std::move(result);
}

void vhdl_typecheckt::typecheck()
{
  // the root declarative region: package STANDARD (IEEE 1076-2008 12.1)
  push_scope(irep_idt{});
  add_predefined_types();
  add_ieee_packages();

  // the design units of the design file, in order
  typecheck_design_units();

  // The module is an entity. Find the entity and its architecture;
  // when there are multiple, the last one is used.
  auto e_it = work_units.find(module_name);

  if(e_it == work_units.end() || e_it->second.kind != design_unitt::ENTITY)
    throw errort{}.with_location(source_locationt::nil())
      << "entity `" << module_name << "' not found";

  auto &entity = e_it->second;

  if(entity.architectures.empty())
    throw errort{}.with_location(entity.item->source_location())
      << "no architecture found for entity `" << module_name << "'";

  typecheck_architecture(entity, entity.architectures.back());

  pop_scope();
}

bool vhdl_typecheck(
  const vhdl_parse_treet &parse_tree,
  symbol_table_baset &symbol_table,
  const std::string &module,
  message_handlert &message_handler)
{
  return vhdl_typecheckt(parse_tree, module, symbol_table, message_handler)
    .typecheck_main();
}
