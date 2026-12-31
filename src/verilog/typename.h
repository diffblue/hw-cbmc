/*******************************************************************\

Module: $typename

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_TYPENAME_H
#define CPROVER_VERILOG_TYPENAME_H

#include <util/irep.h>
#include <util/mp_arith.h>

#include <optional>
#include <vector>

class namespacet;
class typet;

/// Verilog's $left
mp_integer verilog_left(const typet &);

/// Verilog's $right
mp_integer verilog_right(const typet &);

/// The range of a dimension of an array or vector
struct verilog_dimensiont
{
  mp_integer left, right;
};

/// The dimensions of the given type for the array query functions
/// (1800-2017 20.7), slowest varying first, i.e., unpacked dimensions
/// before packed ones. A scalar has no dimensions. Dynamically sized
/// dimensions are given as {}.
std::vector<std::optional<verilog_dimensiont>>
verilog_dimensions(const typet &);

/// True for the names of the array query functions (1800-2017 20.7)
bool is_verilog_array_query_function(const irep_idt &base_name);

/// Verilog's $unpacked_dimensions
std::size_t verilog_unpacked_dimensions(const typet &);

/// Verilog's $typename
std::string verilog_typename(const typet &, const namespacet &);

#endif
