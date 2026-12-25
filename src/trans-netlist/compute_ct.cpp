/*******************************************************************\

Module: Approximation of CT

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "compute_ct.h"

/// Every reachable state is reachable via a path on which all states
/// are different, and hence, with at most 2^n-1 transitions, where n
/// is the number of latches.
///
/// The structure of the LDG does not yield a better sound bound in
/// general: the components of the design are composed synchronously,
/// and hence, the diameter may be the product of the diameters of the
/// components, even when the components form a chain, as in a counter
/// whose bits are separate components.
unsigned compute_ct(const ldgt &ldg)
{
  // 2^10 - 1 > MAX_CT
  if(ldg.latches.size() >= 10)
    return MAX_CT;

  return (1u << ldg.latches.size()) - 1;
}
