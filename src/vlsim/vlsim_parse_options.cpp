/*******************************************************************\

Module: vlsim Main Module

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vlsim_parse_options.h"

#include <util/exit_codes.h>
#include <util/help_formatter.h>
#include <util/mp_arith.h>
#include <util/prefix.h>
#include <util/string2int.h>
#include <util/string_utils.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/show_modules.h>
#include <verilog/top_level_modules.h>
#include <verilog/verilog_ebmc_language.h>
#include <verilog/verilog_typecheck.h>

#include "vl_simulator.h"
#include "vlsim_version.h"

#include <iostream>

static bool
has_module(const std::list<verilog_ebmc_languaget::parse_treet> &parse_trees)
{
  for(auto &parse_tree : parse_trees)
    for(auto &item : parse_tree.items)
      if(item.id() == ID_verilog_module)
        return true;

  return false;
}

static int vlsim(const cmdlinet &cmdline, message_handlert &message_handler)
{
  if(cmdline.args.empty())
    throw ebmc_errort{}.with_exit_code(1) << "no input file given";

  verilog_ebmc_languaget lang(cmdline, message_handler);

  if(cmdline.isset("preprocess"))
  {
    lang.preprocess();
    return 0;
  }

  if(cmdline.isset("show-parse"))
  {
    lang.show_parse();
    return 0;
  }

  auto parse_trees = lang.parse();

  if(cmdline.isset("show-modules"))
  {
    lang.show_modules(parse_trees).plain_text(std::cout);
    return 0;
  }

  // Elaborate: typecheck, without synthesis.
  auto symbol_table = lang.elaborate_compilation_units(parse_trees);

  // A design without modules, e.g., with only packages or classes,
  // is complete once the compilation units are elaborated.
  if(!cmdline.isset("top") && !has_module(parse_trees))
    return 0;

  auto tops = top_level_modules(parse_trees, cmdline);

  lang.check_top_level_parameters(tops, symbol_table);

  const bool warn_implicit_nets = cmdline.isset("warn-implicit-nets");
  messaget log(message_handler);

  for(const auto &top : tops)
  {
    const auto module_sym = verilog_module_symbol(top);
    log.status() << "Type-checking " << module_sym << messaget::eom;

    if(verilog_typecheck(
         symbol_table,
         module_sym,
         parse_trees.front().standard,
         warn_implicit_nets,
         message_handler,
         lang.top_level_parameter_assignments(
           module_sym, parse_trees.front().standard, symbol_table)))
    {
      log.error() << "CONVERSION ERROR" << messaget::eom;
      throw ebmc_errort{}.with_exit_code(2);
    }
  }

  // Run simulation on each top-level module.
  int result = 0;
  for(const auto &top : tops)
  {
    const auto module_sym = verilog_module_symbol(top);
    vl_simulatort simulator(symbol_table, message_handler);
    if(cmdline.isset("max-steps"))
      simulator.max_steps = string2integer(cmdline.get_value("max-steps"));
    int code = simulator.simulate(module_sym);
    if(code != 0)
      result = code;
  }
  return result;
}

/// Turns the Verilog-style arguments +name+value1+value2+... into values
/// of the option with the given name, as ebmc does.
static void plus_arg(cmdlinet &cmdline, const std::string &name)
{
  const std::string prefix = '+' + name + '+';
  cmdlinet::argst remaining_args;

  for(const auto &arg : cmdline.args)
  {
    if(has_prefix(arg, prefix))
    {
      for(const auto &value : split_string(arg.substr(prefix.size()), '+'))
        if(!value.empty())
          cmdline.set(name, value);
    }
    else
      remaining_args.push_back(arg);
  }

  cmdline.args = std::move(remaining_args);
}

/*******************************************************************\

Function: vlsim_parse_optionst::doit

  Inputs:

 Outputs:

 Purpose: invoke main modules

\*******************************************************************/

int vlsim_parse_optionst::doit()
{
  if(cmdline.isset("verbosity"))
    ui_message_handler.set_verbosity(
      unsafe_string2unsigned(cmdline.get_value("verbosity")));
  else
    ui_message_handler.set_verbosity(messaget::M_STATUS);

  // -E is a synonym for --preprocess, as with C compilers.
  if(cmdline.isset('E'))
    cmdline.set("preprocess");

  // Process Verilog-style +plusarg+ arguments.
  plus_arg(cmdline, "define");
  plus_arg(cmdline, "incdir");

  if(cmdline.isset("version"))
  {
    std::cout << VLSIM_VERSION << '\n';
    return 0;
  }

  try
  {
    return vlsim(cmdline, ui_message_handler);
  }
  catch(const ebmc_errort &ebmc_error)
  {
    if(!ebmc_error.what().empty())
    {
      messaget message(ui_message_handler);
      if(ebmc_error.location().is_not_nil())
        message.error().source_location = ebmc_error.location();
      message.error() << "error: " << messaget::red << ebmc_error.what()
                      << messaget::reset << messaget::eom;
    }
    return ebmc_error.exit_code().value_or(CPROVER_EXIT_EXCEPTION);
  }
}

/*******************************************************************\

Function: vlsim_parse_optionst::help

  Inputs:

 Outputs:

 Purpose: display command line help

\*******************************************************************/

void vlsim_parse_optionst::help()
{
  std::cout
    << "\n"
    << banner_string("VLSIM", VLSIM_VERSION) << '\n'
    << "* *                  Copyright (C) 2025                     * *\n"
       "* *                 dkr@amazon.com                   * *\n"
       "\n";

  std::cout << help_formatter(
    // clang-format off
    "Usage:\tPurpose:\n"
    "\n"
    " {bvlsim} [{y-?}] [{y-h}] [{y--help}] \t show help\n"
    " {bvlsim} {ufile} {u...}      \t source file names\n"
    "\n"
    "Options:\n"
    " {y--top} {uname}               \t set top module\n"
    " {y--parameter} {uname=value}   \t override a parameter of the top module\n"
    " {y-I} {upath}                  \t set include path\n"
    " {y+incdir+}{upath}[{y+}{upath}...] \t set include path\n"
    " {y-D} {uname}                  \t set preprocessor define\n"
    " {y+define+}{uname}[={uvalue}]  \t set preprocessor define(s)\n"
    " {y--systemverilog}             \t force SystemVerilog mode\n"
    " {y--1800-2023}, {y--1800-2017}, {y--1800-2012}, {y--1800-2009}, {y--1800-2005}\n"
    "                             \t use the given SystemVerilog standard\n"
    " {y--1364-2005}, {y--1364-2001}, {y--1364-2001-noconfig}, {y--1364-1995}\n"
    "                             \t use the given Verilog standard\n"
    " {y--warn-implicit-nets}        \t warn about implicit nets\n"
    " {y--max-steps} {un}            \t stop a time step after {un} statements\n"
    "                              \t (default 10000000, 0 for no limit)\n"
    " {y--verbosity} {u#}            \t verbosity level\n"
    "\n"
    "Actions:\n"
    " {y--preprocess}, {y-E}         \t output the preprocessed source file\n"
    " {y--show-parse}                \t show the parse tree\n"
    " {y--show-modules}              \t show a list of the modules\n"
    // clang-format on
    "\n");
}
