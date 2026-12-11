/*******************************************************************\

Module: Elaboration of Verilog Compilation Units

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "verilog_elaborate_compilation_unit.h"

#include <ebmc/ebmc_error.h>

#include "verilog_bind.h"
#include "verilog_typecheck.h"

#include <set>

/// 1800-2017 6.18: "The actual data type definition of a forward typedef
/// declaration shall be resolved within the same local scope or generate
/// block. It shall be an error if the type_identifier does not resolve to
/// a data type."
static void check_forward_typedefs(const verilog_parse_treet &parse_tree)
{
  std::set<irep_idt> defined;

  for(auto &item : parse_tree.items)
  {
    if(item.id() == ID_decl)
    {
      auto &decl = to_verilog_decl(item);
      if(decl.get_class() == ID_typedef)
      {
        for(auto &declarator : decl.declarators())
          defined.insert(declarator.base_name());
      }
    }
    else if(item.id() == ID_verilog_class)
      defined.insert(to_verilog_class(item).base_name());
  }

  for(auto &item : parse_tree.items)
  {
    if(item.id() == ID_decl)
    {
      auto &decl = to_verilog_decl(item);
      if(
        decl.get_class() == ID_typedef && decl.declarators().empty() &&
        defined.find(decl.get(ID_base_name)) == defined.end())
      {
        throw ebmc_errort{}
            .with_location(decl.source_location())
            .with_exit_code(2)
          << "forward typedef " << decl.get(ID_base_name)
          << " does not resolve to a data type";
      }
    }
  }
}

/// 1800-2017 18.5.1: "It shall be an error if an explicit
/// constraint prototype has no corresponding constraint block."
static void check_extern_constraints(const verilog_parse_treet &parse_tree)
{
  std::set<std::pair<irep_idt, irep_idt>> defined;

  for(auto &item : parse_tree.items)
  {
    if(item.id() == ID_verilog_constraint)
    {
      defined.emplace(item.get(ID_verilog_class_scope), item.get(ID_base_name));
    }
  }

  for(auto &item : parse_tree.items)
  {
    if(item.id() == ID_verilog_class)
    {
      auto &class_decl = to_verilog_class(item);
      for(auto &class_item : class_decl.module_items())
      {
        if(
          class_item.id() == ID_verilog_constraint &&
          class_item.get_bool(ID_extern) &&
          defined.count(
            {class_decl.base_name(), class_item.get(ID_base_name)}) == 0)
        {
          throw ebmc_errort{}
              .with_location(class_item.source_location())
              .with_exit_code(2)
            << "extern constraint " << class_item.get(ID_base_name)
            << " has no constraint block";
        }
      }
    }
  }
}

void verilog_elaborate_compilation_unit(
  const verilog_parse_treet &parse_tree,
  bool warn_implicit_nets,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  check_forward_typedefs(parse_tree);
  check_extern_constraints(parse_tree);

  for(auto &item : parse_tree.items)
  {
    if(item.id() == ID_verilog_module || item.id() == ID_verilog_checker)
    {
      auto identifier =
        verilog_module_symbol(to_verilog_module_source(item).base_name());
      copy_module_source(item, identifier, symbol_table);
    }
    else if(item.id() == ID_verilog_interface)
    {
      auto identifier =
        verilog_module_symbol(to_verilog_interface(item).base_name());
      copy_module_source(item, identifier, symbol_table);
    }
    else if(item.id() == ID_verilog_package)
    {
      // IEEE 1800 2017 26.3 Referencing data in packages
      // "The compilation of a package shall precede the compilation of
      // scopes in which the package is imported."
      // We hence elaborate packages in their given order.

      messaget log{message_handler};

      // copy source
      auto identifier =
        verilog_package_identifier(to_verilog_module_source(item).base_name());
      copy_module_source(item, identifier, symbol_table);

      // type check the package
      log.status() << "Type-checking " << identifier << messaget::eom;

      if(verilog_typecheck(
           symbol_table,
           identifier,
           parse_tree.standard,
           warn_implicit_nets,
           message_handler))
      {
        log.error() << "CONVERSION ERROR" << messaget::eom;
        throw ebmc_errort{}.with_exit_code(2);
      }
    }
    else if(item.id() == ID_decl)
    {
      // compilation-unit scoped nets, variables, typedefs, functions,
      // tasks, parameters
      try
      {
        verilog_typecheckt verilog_typecheck(
          parse_tree.standard,
          warn_implicit_nets,
          symbol_table,
          message_handler);
        verilog_typecheck.typecheck_decl(to_verilog_decl(item));
      }
      catch(const typecheckt::errort &error)
      {
        if(!error.what().empty())
        {
          throw ebmc_errort{}.with_location(error.source_location())
            << error.what();
        }
        else
          throw ebmc_errort{};
      }
    }
    else if(
      item.id() == ID_parameter_decl || item.id() == ID_local_parameter_decl)
    {
      // compilation-unit scoped parameters
      try
      {
        verilog_typecheckt verilog_typecheck(
          parse_tree.standard,
          warn_implicit_nets,
          symbol_table,
          message_handler);
        verilog_typecheck.typecheck_parameter_decl(
          static_cast<const verilog_module_itemt &>(item));
      }
      catch(const typecheckt::errort &error)
      {
        if(!error.what().empty())
        {
          throw ebmc_errort{}.with_location(error.source_location())
            << error.what();
        }
        else
          throw ebmc_errort{};
      }
    }
    else if(item.id() == ID_verilog_property_declaration)
    {
      // compilation-unit scoped property declaration (1800-2017 3.12.1)
      try
      {
        verilog_typecheckt verilog_typecheck(
          parse_tree.standard,
          warn_implicit_nets,
          symbol_table,
          message_handler);
        verilog_typecheck.typecheck_property_declaration(
          to_verilog_property_declaration(static_cast<const exprt &>(item)));
      }
      catch(const typecheckt::errort &error)
      {
        if(!error.what().empty())
        {
          throw ebmc_errort{}.with_location(error.source_location())
            << error.what();
        }
        else
          throw ebmc_errort{};
      }
    }
    else if(item.id() == ID_verilog_bind_directive)
    {
      // IEEE 1800-2017 23.11; registered here, and applied
      // when the target is elaborated.
      register_bind_directive(
        to_verilog_bind_directive(static_cast<const exprt &>(item)),
        symbol_table);
    }
    else if(item.id() == ID_verilog_class)
    {
      try
      {
        verilog_typecheckt verilog_typecheck(
          parse_tree.standard,
          warn_implicit_nets,
          symbol_table,
          message_handler);
        verilog_typecheck.typecheck_class(to_verilog_class(item));
      }
      catch(const typecheckt::errort &error)
      {
        if(!error.what().empty())
        {
          throw ebmc_errort{}.with_location(error.source_location())
            << error.what();
        }
        else
          throw ebmc_errort{};
      }
    }
  }
}
