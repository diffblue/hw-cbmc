/*******************************************************************\

Module: Verilog Standard

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_STANDARD_H
#define CPROVER_VERILOG_STANDARD_H

#include <filesystem>
#include <optional>
#include <string>

// This follows the version specifier in 1800-2017 Sec 22.14.
// "V2005_VIS" is an extension, meant to cover the variant of
// Verilog that the VIS model checker accepts.
// "V2005_SMV" is an extension, meant to cover the variant of
// Verilog that the Cadence SMV model checker accepts.
enum class verilog_standardt
{
  NOT_SET,
  V1995,
  V2001_NOCONFIG,
  V2001,
  V2005,
  V2005_VIS,
  V2005_SMV,
  SV2005,
  SV2009,
  SV2012,
  SV2017,
  SV2023
};

/// Returns the version specifier for the given standard, as used
/// in 1800-2017 Sec 22.14, e.g., "1800-2017".
std::string as_string(verilog_standardt);

/// Returns the standard for the given version specifier, e.g.,
/// "1800-2017", following 1800-2017 Sec 22.14, or an empty optional
/// when the string is not one of these specifiers. The extensions
/// V2005_VIS and V2005_SMV are not recognised.
std::optional<verilog_standardt>
verilog_standard_from_string(const std::string &);

// default for .sv files
constexpr verilog_standardt default_sv_standard = verilog_standardt::SV2017;

// default for .v files
constexpr verilog_standardt default_verilog_standard =
  verilog_standardt::V2005_SMV;

/// Returns the default standard for the given file, based on its
/// extension: \ref default_sv_standard for ".sv" files, and
/// \ref default_verilog_standard otherwise.
verilog_standardt default_standard(const std::filesystem::path &);

#endif // CPROVER_VERILOG_STANDARD_H
