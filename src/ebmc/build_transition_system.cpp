/*******************************************************************\

Module: Transition Systems for EBMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "build_transition_system.h"

#include <util/cmdline.h>
#include <util/message.h>

#ifndef _MSC_VER
#  include <aiger/aiger_ebmc_language.h>
#endif
#include <btor/btor_ebmc_language.h>
#include <lean-frontend/lean_frontend_ebmc_language.h>
#include <smvlang/smv_ebmc_language.h>
#include <tlalang/tla_ebmc_language.h>
#include <verilog/verilog_ebmc_language.h>
#include <vhdl/vhdl_ebmc_language.h>

#include "ebmc_error.h"
#include "transition_system.h"

#include <fstream>
#include <set>

static std::set<std::string> file_extensions(const cmdlinet::argst &args)
{
  std::set<std::string> result;

  for(auto &arg : args)
  {
    std::size_t ext_pos = arg.rfind('.');

    if(ext_pos != std::string::npos)
    {
      auto ext = std::string(arg, ext_pos + 1, std::string::npos);
      result.insert(ext);
    }
  }

  return result;
}

std::optional<transition_systemt> ebmc_languagest::transition_system()
{
  if(cmdline.args.empty())
  {
    throw ebmc_errort{} << "no input file given";
  }

  auto extensions = file_extensions(cmdline.args);
  auto ext_used = [&extensions](const char *ext)
  { return extensions.find(ext) != extensions.end(); };

  bool have_smv = ext_used("smv");
  bool have_verilog = ext_used("v") || ext_used("sv");

#ifndef _MSC_VER
  bool have_aiger = ext_used("aig") || ext_used("aag");
#else
  bool have_aiger = false;
#endif

  bool have_btor = ext_used("btor") || ext_used("btor2");
  bool have_vhdl = ext_used("vhd") || ext_used("vhdl");
  bool have_tla = ext_used("tla");

  if(
    (have_smv ? 1 : 0) + (have_verilog ? 1 : 0) + (have_aiger ? 1 : 0) +
      (have_btor ? 1 : 0) + (have_vhdl ? 1 : 0) + (have_tla ? 1 : 0) >
    1)
  {
    throw ebmc_errort{} << "no support for mixed-language models";
  }

  // the initial-state constraints are expressions in Verilog
  if(cmdline.isset("initial") && !have_verilog)
  {
    throw ebmc_errort{}.with_exit_code(1)
      << "--initial requires Verilog or SystemVerilog input";
  }

  if(cmdline.isset("lean-frontend"))
  {
    if(!have_verilog)
    {
      throw ebmc_errort{}.with_exit_code(1)
        << "--lean-frontend requires Verilog or SystemVerilog input";
    }

    return lean_frontend_ebmc_languaget{cmdline, message_handler}
      .transition_system();
  }

  if(have_smv)
  {
    return smv_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else if(have_verilog)
  {
    return verilog_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else if(have_aiger)
  {
#ifndef _MSC_VER
    return aiger_ebmc_languaget{cmdline, message_handler}.transition_system();
#endif
  }
  else if(have_btor)
  {
    return btor_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else if(have_vhdl)
  {
    return vhdl_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else if(have_tla)
  {
    return tla_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else
  {
    throw ebmc_errort{} << "no support for given input file extensions";
  }
}
