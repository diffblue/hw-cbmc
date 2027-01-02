/*******************************************************************\

Module: Verilog Simulator Values

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_value.h"

#include <util/arith_tools.h>

vl_valuet vl_valuet::all_x(std::size_t width)
{
  return {0, power(2, width) - 1};
}

vl_valuet vl_valuet::all_z(std::size_t width)
{
  const mp_integer ones = power(2, width) - 1;
  return {ones, ones};
}

mp_integer vl_valuet::number() const
{
  return is_known() ? aval : aval - bitwise_and(aval, bval);
}

vl_valuet vl_valuet::pattern(std::size_t width) const
{
  const mp_integer modulus = power(2, width);
  mp_integer a = aval % modulus;
  if(a < 0)
    a += modulus;
  return {std::move(a), bval % modulus};
}

std::vector<vl_logict> vl_valuet::bits(std::size_t width) const
{
  const vl_valuet p = pattern(width);
  // these have the MSB first
  const std::string a = integer2binary(p.aval, width);
  const std::string b = integer2binary(p.bval, width);

  std::vector<vl_logict> result(width);
  for(std::size_t i = 0; i < width; i++)
  {
    const bool a_bit = a[width - 1 - i] == '1';
    const bool b_bit = b[width - 1 - i] == '1';
    result[i] = b_bit ? (a_bit ? vl_logict::Z : vl_logict::X)
                      : (a_bit ? vl_logict::ONE : vl_logict::ZERO);
  }
  return result;
}

vl_valuet vl_valuet::from_bits(const std::vector<vl_logict> &bits)
{
  std::string a, b;
  for(auto it = bits.rbegin(); it != bits.rend(); ++it)
  {
    a += *it == vl_logict::ONE || *it == vl_logict::Z ? '1' : '0';
    b += *it == vl_logict::X || *it == vl_logict::Z ? '1' : '0';
  }
  return {binary2integer(a, false), binary2integer(b, false)};
}
