/*******************************************************************\

Module: Verilog Simulator Values

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VLSIM_VL_VALUE_H
#define CPROVER_VLSIM_VL_VALUE_H

#include <util/mp_arith.h>

#include <cstddef>
#include <utility>
#include <vector>

/// The value of a bit, 1800-2017 6.3.1
enum class vl_logict : char
{
  ZERO,
  ONE,
  X,
  Z
};

/// A four-valued value.  The encoding of the bits is that of
/// verilog/aval_bval_encoding.h:
///
/// bval aval | value
/// ----------|------
///   0    0  |   0
///   0    1  |   1
///   1    0  |   X
///   1    1  |   Z
///
/// If there is no x or z bit, then bval is zero and aval is the number,
/// which may be negative.  Otherwise, both are non-negative bit patterns.
class vl_valuet
{
public:
  mp_integer aval = 0, bval = 0;

  vl_valuet() = default;

  // NOLINTNEXTLINE(runtime/explicit)
  vl_valuet(mp_integer number) : aval(std::move(number))
  {
  }

  vl_valuet(mp_integer _aval, mp_integer _bval)
    : aval(std::move(_aval)), bval(std::move(_bval))
  {
  }

  /// \p width bits that are all x or all z
  static vl_valuet all_x(std::size_t width);
  static vl_valuet all_z(std::size_t width);

  /// true iff there is no x or z bit
  bool is_known() const
  {
    return bval == 0;
  }

  /// The value as a number, where x and z bits are replaced by 0
  /// (1800-2017 6.3.1).
  mp_integer number() const;

  /// The least significant \p width bits, as bit patterns.
  vl_valuet pattern(std::size_t width) const;

  /// The least significant \p width bits, starting with the LSB.
  std::vector<vl_logict> bits(std::size_t width) const;
  static vl_valuet from_bits(const std::vector<vl_logict> &);

  bool operator==(const vl_valuet &other) const
  {
    return aval == other.aval && bval == other.bval;
  }

  bool operator!=(const vl_valuet &other) const
  {
    return !(*this == other);
  }
};

#endif // CPROVER_VLSIM_VL_VALUE_H
