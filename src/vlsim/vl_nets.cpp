/*******************************************************************\

Module: Verilog Simulator Nets

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_nets.h"

#include <util/invariant.h>

/// The value of a net without a driver that is not z: 1800-2017 6.6.5
/// for tri0 and tri1, and 6.6.6 for supply0 and supply1.  A trireg net
/// (6.6.4) keeps its value, which is x initially.
static vl_logict undriven_value(const irep_idt &kind)
{
  if(kind == ID_tri0 || kind == ID_supply0)
    return vl_logict::ZERO;
  else if(kind == ID_tri1 || kind == ID_supply1)
    return vl_logict::ONE;
  else if(kind == ID_trireg)
    return vl_logict::X;
  else
    return vl_logict::Z;
}

void vl_netst::add(
  const irep_idt &identifier,
  std::size_t width,
  const irep_idt &kind)
{
  auto result = nets.emplace(identifier, nett{bits.size(), width});

  if(result.second)
  {
    for(std::size_t i = 0; i < width; i++)
    {
      const std::size_t nr = bits.size();
      bits.push_back({identifier, kind, nr, undriven_value(kind), {nr}, {}});
    }
  }
  else if(kind != ID_wire)
  {
    const nett &net = result.first->second;
    for(std::size_t i = 0; i < net.width; i++)
    {
      bitt &bit = bits[net.first_bit + i];
      bit.kind = kind;
      bit.value = undriven_value(kind);
    }
  }
}

std::size_t vl_netst::root(std::size_t bit) const
{
  while(bits[bit].parent != bit)
    bit = bits[bit].parent;
  return bit;
}

std::size_t vl_netst::first_bit(const slicet &slice) const
{
  auto it = nets.find(slice.identifier);
  PRECONDITION(it != nets.end());
  PRECONDITION(slice.bottom + slice.width <= it->second.width);
  return it->second.first_bit + slice.bottom;
}

void vl_netst::collapse(const slicet &outer, const slicet &inner)
{
  PRECONDITION(outer.width == inner.width);
  const std::size_t outer_bit = first_bit(outer);
  const std::size_t inner_bit = first_bit(inner);

  for(std::size_t i = 0; i < outer.width; i++)
  {
    const std::size_t to = root(outer_bit + i), from = root(inner_bit + i);
    if(to == from)
      continue;

    bitt &to_bit = bits[to];
    bitt &from_bit = bits[from];

    from_bit.parent = to;
    to_bit.members.insert(
      to_bit.members.end(), from_bit.members.begin(), from_bit.members.end());
    to_bit.drivers.insert(
      to_bit.drivers.end(), from_bit.drivers.begin(), from_bit.drivers.end());

    // 1800-2017 Table 23-1
    if(to_bit.kind == ID_wire || to_bit.kind == ID_tri)
      to_bit.kind = from_bit.kind;
    to_bit.value = undriven_value(to_bit.kind);
  }
}

std::size_t vl_netst::add_driver(const slicet &slice)
{
  const std::size_t nr = drivers.size();
  const std::size_t first = first_bit(slice);
  drivers.push_back({first, std::vector<vl_logict>(slice.width, vl_logict::Z)});
  for(std::size_t i = 0; i < slice.width; i++)
    bits[root(first + i)].drivers.emplace_back(nr, i);
  return nr;
}

/// The value of the bit given the values of its drivers.  The result does
/// not depend on the order of the drivers.
vl_logict vl_netst::resolve(const bitt &bit) const
{
  const irep_idt &kind = bit.kind;

  // The supply strength dominates, 1800-2017 28.15.3
  if(kind == ID_supply0 || kind == ID_supply1)
    return undriven_value(kind);

  bool has_0 = false, has_1 = false, has_x = false;
  for(const auto &[driver, index] : bit.drivers)
  {
    switch(drivers[driver].value[index])
    {
    case vl_logict::ZERO:
      has_0 = true;
      break;
    case vl_logict::ONE:
      has_1 = true;
      break;
    case vl_logict::X:
      has_x = true;
      break;
    case vl_logict::Z:
      break;
    }
  }

  // no driver, or all drivers are z
  if(!has_0 && !has_1 && !has_x)
    return kind == ID_trireg ? bit.value : undriven_value(kind);

  // wired and: 1800-2017 Table 6-3
  if(has_0 && (kind == ID_wand || kind == ID_triand))
    return vl_logict::ZERO;

  // wired or: 1800-2017 Table 6-4
  if(has_1 && (kind == ID_wor || kind == ID_trior))
    return vl_logict::ONE;

  // 1800-2017 Tables 6-2, 6-5, 6-6
  if(has_x || (has_0 && has_1))
    return vl_logict::X;

  return has_1 ? vl_logict::ONE : vl_logict::ZERO;
}

std::set<irep_idt> vl_netst::drive(std::size_t nr, const vl_valuet &value)
{
  PRECONDITION(nr < drivers.size());
  drivert &driver = drivers[nr];
  auto new_value = value.bits(driver.value.size());
  std::swap(driver.value, new_value);

  std::set<irep_idt> changed;
  for(std::size_t i = 0; i < driver.value.size(); i++)
  {
    if(driver.value[i] == new_value[i])
      continue;

    bitt &bit = bits[root(driver.first_bit + i)];
    const vl_logict resolved = resolve(bit);
    if(bit.value != resolved)
    {
      bit.value = resolved;
      for(auto member : bit.members)
        changed.insert(bits[member].identifier);
    }
  }
  return changed;
}

vl_valuet vl_netst::value(const irep_idt &identifier) const
{
  auto it = nets.find(identifier);
  PRECONDITION(it != nets.end());
  std::vector<vl_logict> result;
  result.reserve(it->second.width);
  for(std::size_t i = 0; i < it->second.width; i++)
    result.push_back(bits[root(it->second.first_bit + i)].value);
  return vl_valuet::from_bits(result);
}

std::vector<irep_idt> vl_netst::identifiers() const
{
  std::vector<irep_idt> result;
  for(const auto &net : nets)
    result.push_back(net.first);
  return result;
}
