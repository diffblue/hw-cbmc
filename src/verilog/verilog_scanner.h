/*******************************************************************\

Module: Verilog Scanner

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_SCANNER_H
#define CPROVER_VERILOG_SCANNER_H

#include "verilog_standard.h"

#include <vector>

/// the state of the Verilog scanner
class verilog_scannert
{
public:
  explicit verilog_scannert(verilog_standardt __standard) : standard(__standard)
  {
  }

  // to determine the set of keyworkds
  verilog_standardt standard;

  // for `begin_keywords and `end_keywords
  std::vector<verilog_standardt> standard_stack;

  // for lexing strings
  std::string string_literal;
};

#endif
