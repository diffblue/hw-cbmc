/*******************************************************************\

Module: Verilog Simulator Nets

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VLSIM_VL_NETS_H
#define CPROVER_VLSIM_VL_NETS_H

#include <util/irep.h>

#include "vl_value.h"

#include <map>
#include <set>
#include <vector>

/// The nets of a design and their drivers.  The value of a net is the
/// resolution of the values of all of its drivers, 1800-2017 6.6.  All
/// drivers have the same strength.
class vl_netst
{
public:
  /// Adds a net of the given type, e.g., ID_wire or ID_wand.  If there is
  /// one already, e.g., since it is also declared as a port, then its type
  /// is changed, unless the new type is ID_wire.
  void add(const irep_idt &identifier, std::size_t width, const irep_idt &kind);

  bool contains(const irep_idt &identifier) const
  {
    return nets.find(identifier) != nets.end();
  }

  /// A range of the bits of a net.
  struct slicet
  {
    irep_idt identifier;
    std::size_t bottom, width;
  };

  /// Makes two ranges of the same width denote the same nets, as done by
  /// port connections, 1800-2017 23.3.3.7.  \p outer is the net outside of
  /// the instance, and its type dominates unless it is a wire.  Must be
  /// done before the first call to drive.
  void collapse(const slicet &outer, const slicet &inner);

  /// Adds a driver of the given bits.  Its value is z initially.
  /// Returns the number of the driver.
  std::size_t add_driver(const slicet &);

  /// Sets the value of a driver, and returns the nets whose value changes.
  std::set<irep_idt> drive(std::size_t driver, const vl_valuet &);

  /// The value of a net, as a bit pattern.
  vl_valuet value(const irep_idt &identifier) const;

  /// The identifiers of all nets
  std::vector<irep_idt> identifiers() const;

protected:
  /// A single bit.  Bits that are collapsed form a tree, whose root has
  /// the drivers, the type and the value.
  struct bitt
  {
    irep_idt identifier, kind;
    std::size_t parent;
    vl_logict value;
    /// the bits that are collapsed with this one, including itself
    std::vector<std::size_t> members;
    /// pairs of driver and bit of the driver
    std::vector<std::pair<std::size_t, std::size_t>> drivers;
  };
  std::vector<bitt> bits;

  struct nett
  {
    std::size_t first_bit, width;
  };
  std::map<irep_idt, nett> nets;

  struct drivert
  {
    std::size_t first_bit;
    std::vector<vl_logict> value;
  };
  std::vector<drivert> drivers;

  std::size_t root(std::size_t bit) const;
  std::size_t first_bit(const slicet &) const;
  vl_logict resolve(const bitt &) const;
};

#endif // CPROVER_VLSIM_VL_NETS_H
