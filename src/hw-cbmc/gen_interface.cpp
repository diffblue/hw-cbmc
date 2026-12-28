/*******************************************************************\

Module: Variable Mapping HDL<->C

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <set>
#include <sstream>

#include <util/config.h>
#include <util/ebmc_util.h>
#include <util/std_types.h>

#include "gen_interface.h"

class gen_interfacet
{
public:
  gen_interfacet(
    const symbol_table_baset &_symbol_table,
    std::ostream &_out,
    std::ostream &_err)
    : symbol_table(_symbol_table), out(_out), err(_err)
  {
  }

  void gen_interface(const symbolt &top_module, bool have_bound);

protected:
  const symbol_table_baset &symbol_table;
  std::ostream &out, &err;

  std::set<irep_idt> modules_done;
  std::set<irep_idt> modules_in_progress;

  std::map<std::string, std::string> typedef_map;
  std::stringstream stypedef;

  const symbolt &lookup(const irep_idt &identifier);
  std::string gen_declaration(const symbolt &symbol);

  irep_idt find_instance(const symbolt &module) const;
  void gen_module(const symbolt &module, std::ostream &os);
  void gen_scope(
    const std::string &prefix,
    const std::string &scope_name,
    const std::string &struct_name,
    const std::string &heading,
    std::ostream &os);
  std::string
  block_scope_name(const std::string &scope_name, const symbolt &block);

  std::string type_to_string(const typet& type);
};

/*******************************************************************\

Function: gen_interfacet::lookup

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

const symbolt &gen_interfacet::lookup(const irep_idt &identifier)
{
  symbol_table_baset::symbolst::const_iterator it =
    symbol_table.symbols.find(identifier);

  if(it==symbol_table.symbols.end())
  {
    err << "failed to find identifier " << identifier << std::endl;
    throw 0;
  }

  return it->second;
}

/*******************************************************************\

Function: gen_interfacet::gen_declaration

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string gen_interfacet::gen_declaration(const symbolt &symbol)
{
  std::string result;
  result += type_to_string(symbol.type);
  result += " ";
  result += id2string(symbol.base_name);
  return result;
}

/*******************************************************************\

Function: gen_interfacet::gen_declaration

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string gen_interfacet::type_to_string(const typet& type)
{
  if(type.id()==ID_bool)
  {
    return "_Bool";
  }
  else if(type.id()==ID_unsignedbv || type.id()==ID_signedbv)
  {
    unsigned width=
      type.id()==ID_unsignedbv?
        to_unsignedbv_type(type).get_width():
        to_signedbv_type(type).get_width();
    
    std::string sign=type.id()==ID_unsignedbv?"unsigned ":"signed ";
    
    std::string type_str=sign;
    
    // Is there some integer type that fits?
    if(width==config.ansi_c.char_width)
      type_str+="char";
    else if(width==config.ansi_c.short_int_width)
      type_str+="short int";
    else if(width==config.ansi_c.int_width)
      type_str+="int";
    else if(width==config.ansi_c.long_int_width)
      type_str+="long int";
    else if(width==config.ansi_c.long_long_int_width)
      type_str+="long long int";
    else
      type_str+="__CPROVER_bitvector["+std::to_string(width)+"]";
    
    std::string name="_u"+std::to_string(width);

    std::map<std::string,std::string>::const_iterator cit =
      typedef_map.find(type_str);
      
    if(cit!=typedef_map.end())
      return cit->second; // it's already there

    typedef_map[type_str]=name;

    stypedef << "typedef " << type_str << " " 
             << name << ";\n";

    return name;
  }
  else if(type.id()==ID_array)
  {
    auto &array_type = to_array_type(type);
    const exprt &size_expr = array_type.size();

    mp_integer size = 0;
    to_integer_non_constant(size_expr, size);

    std::string stype_str = type_to_string(array_type.element_type());
    std::string array_str = "[" + integer2string(size)+"]" ;
    std::string key_str = stype_str + array_str;

    std::map<std::string,std::string>::const_iterator cit =
      typedef_map.find(key_str);
      
    if(cit != typedef_map.end())
    {
      // it's already there
      return cit->second;
    }

    std::string new_type =
      "_array_of_" + integer2string(size) +"_" + stype_str;
    
    typedef_map[key_str] = new_type;
    
    stypedef << "typedef " << stype_str << " " << new_type
             << array_str << ";\n";
    return new_type;
  }
  else
  {
    // what else can it be?
    err << "Case " << type.id() << " not implemented" << std::endl;
    throw 0;
  }
}

/*******************************************************************\

Function: gen_interfacet::find_instance

  Inputs:

 Outputs:

 Purpose: Find the elaborated instance for a module type symbol.

\*******************************************************************/

irep_idt gen_interfacet::find_instance(const symbolt &module) const
{
  const std::string &name = id2string(module.name);
  const std::string suffix = "$module";

  if(
    name.size() > suffix.size() &&
    name.compare(name.size() - suffix.size(), suffix.size(), suffix) == 0)
  {
    return name.substr(0, name.size() - suffix.size());
  }

  return "Verilog::$root." + id2string(module.base_name);
}

/*******************************************************************\

Function: gen_interfacet::gen_module

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void gen_interfacet::gen_module(
  const symbolt &module,
  std::ostream &os)
{
  if(modules_done.find(module.name)!=modules_done.end())
    return;

  if(modules_in_progress.find(module.name)!=modules_in_progress.end())
  {
    err << "cyclic module instantiation in module " << module.name
        << std::endl;
    throw 0;
  }

  std::set<irep_idt>::iterator
    in_progress_it=modules_in_progress.insert(module.name).first;

  irep_idt instance_name = find_instance(module);
  std::string instance_prefix = id2string(instance_name) + ".";

  gen_scope(
    instance_prefix,
    id2string(module.base_name),
    "module_" + id2string(module.base_name),
    "Module " + id2string(module.name),
    os);

  modules_in_progress.erase(in_progress_it);

  modules_done.insert(module.name);
}

/*******************************************************************\

Function: gen_interfacet::block_scope_name

  Inputs: name of the enclosing scope, symbol of a named block

 Outputs: name of the scope of the block, used for its struct name

 Purpose:

\*******************************************************************/

std::string gen_interfacet::block_scope_name(
  const std::string &scope_name,
  const symbolt &block)
{
  const std::string &base_name = id2string(block.base_name);

  // Blocks of generate loops are named gen[i], which is not
  // a C identifier.
  if(base_name.find('[') != std::string::npos)
  {
    err << "generate block " << block.display_name()
        << " with index not supported" << std::endl;
    throw 0;
  }

  return scope_name + "_" + base_name;
}

/*******************************************************************\

Function: gen_interfacet::gen_scope

  Inputs: prefix of the symbols in the scope (ending in a dot),
          name of the scope, name of the struct to generate,
          comment to print before the struct

 Outputs:

 Purpose: Generate a struct for the given scope, preceded by the
          structs of the module instances and blocks it
          contains.

\*******************************************************************/

void gen_interfacet::gen_scope(
  const std::string &prefix,
  const std::string &scope_name,
  const std::string &struct_name,
  const std::string &heading,
  std::ostream &os)
{
  // First pass: recurse into sub-module instances
  for(const auto &entry : symbol_table.symbols)
  {
    const symbolt &symbol = entry.second;
    const std::string &name = id2string(entry.first);

    if(name.substr(0, prefix.size()) != prefix)
      continue;

    // Only direct children (no further dots)
    if(name.find('.', prefix.size()) != std::string::npos)
      continue;

    if(symbol.type.id() == ID_verilog_module_instance)
    {
      irep_idt sub_module_name = id2string(entry.first) + "$module";
      if(symbol_table.has_symbol(sub_module_name))
      {
        const symbolt &module_symbol = lookup(sub_module_name);
        gen_module(module_symbol, os);
      }
    }
    else if(symbol.type.id() == ID_named_block)
    {
      const std::string block_scope = block_scope_name(scope_name, symbol);
      gen_scope(
        name + ".", block_scope, "block_" + block_scope, "Block " + name, os);
    }
  }

  os << "// " << heading << '\n' << "\n";

  os << "struct " << struct_name << " {\n";

  for(const auto &entry : symbol_table.symbols)
  {
    const symbolt &symbol = entry.second;
    const std::string &name = id2string(entry.first);

    if(name.substr(0, prefix.size()) != prefix)
      continue;

    // Only direct children
    if(name.find('.', prefix.size()) != std::string::npos)
      continue;

    if(symbol.is_auxiliary)
      continue;

    if(symbol.type.id() == ID_verilog_module_instance)
    {
      irep_idt sub_module_name = id2string(entry.first) + "$module";
      if(symbol_table.has_symbol(sub_module_name))
      {
        const symbolt &module_symbol = lookup(sub_module_name);
        os << "  struct module_" << module_symbol.base_name << " "
           << symbol.base_name;
        os << ";\n";
      }
    }
    else if(symbol.type.id() == ID_named_block)
    {
      os << "  struct block_" << block_scope_name(scope_name, symbol) << " "
         << symbol.base_name << ";\n";
    }
    else if(symbol.type.id()==ID_primitive_module_instance)
    {
    }
    else if(symbol.type.id()==ID_module)
    {
    }
    else if(symbol.type.id()==ID_code)
    {
    }
    else if(symbol.type.id() == ID_verilog_genvar)
    {
    }
    else if(symbol.type.id()!=ID_integer &&
            !symbol.is_property)
    {
      os << "  " << gen_declaration(symbol)
         << ";\n";
    }
  }

  os << "};\n\n";
}

/*******************************************************************\

Function: gen_interfacet::gen_interface

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void gen_interfacet::gen_interface(
  const symbolt &module,
  bool has_bound)
{
  if(has_bound)
  {
    out << "/* Unwinding Bound */\n"
           "\n"
           "extern const unsigned int bound;\n"
           "\n"
           "/* Next Timeframe  */\n"
           "\n"
           "void next_timeframe(void);\n"
           "void set_inputs(void);\n";
  }

  std::stringstream smodule;
  
  gen_module(module, smodule);
  
  out << "\n"
      << "// type declarations\n";
      
  out << stypedef.str() << '\n';
  out << smodule.str() << '\n';

  out << "\n"
      << "// top module\n";
      
  out << "extern struct module_" << module.base_name << " "
      << module.base_name << ";\n";

  out << '\n';
}

/*******************************************************************\

Function: gen_interfacet::gen_interface

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void gen_interface(
  const symbol_table_baset &symbol_table,
  const symbolt &top_module,
  bool have_bound,
  std::ostream &out,
  std::ostream &err)
{
  gen_interfacet gen_interface(symbol_table, out, err);
  gen_interface.gen_interface(top_module, have_bound);
}
