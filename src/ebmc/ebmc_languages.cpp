/*******************************************************************\

Module: Language Registration

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <aiger/aiger_language.h>
#include <btor/btor_language.h>
#include <langapi/mode.h>
#include <smvlang/smv_language.h>
#include <tlalang/tla_language.h>
#include <verilog/verilog_language.h>
#include <vhdl/vhdl_language.h>

#include "ebmc_parse_options.h"

/*******************************************************************\

Function: ebmc_parse_optionst::register_languages

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void ebmc_parse_optionst::register_languages()
{
  register_language(new_smv_language);

  register_language(new_verilog_language);

  register_language(new_vhdl_language);

  register_language(new_aiger_language);

  register_language(new_btor_language);

  register_language(new_tla_language);
}

