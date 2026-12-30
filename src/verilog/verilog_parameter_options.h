/*******************************************************************\

Module: The --parameter Options

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_VERILOG_PARAMETER_OPTIONS_H
#define CPROVER_VERILOG_VERILOG_PARAMETER_OPTIONS_H

#include <string>
#include <utility>
#include <vector>

class cmdlinet;

/// The --parameter options, which have the form name=value.
/// Each result is a pair of the name and the value, which is
/// not yet parsed.
/// Throws an \ref ebmc_errort if an option is not of that form.
std::vector<std::pair<std::string, std::string>>
parameter_options(const cmdlinet &);

#endif // CPROVER_VERILOG_VERILOG_PARAMETER_OPTIONS_H
