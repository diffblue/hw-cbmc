/*******************************************************************\

Module: Declared Types of Bit-Vector Symbols

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "verilog_declared_type.h"

#include <util/arith_tools.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol.h>

#include "verilog_lowering.h"
#include "verilog_simplifier.h"

void set_verilog_declared_type(typet &type, const typet &declared_type)
{
  PRECONDITION(type.id() == ID_unsignedbv || type.id() == ID_bool);
  type.set(ID_C_verilog_declared_type, declared_type);
}

const typet &verilog_declared_type(const symbolt &symbol)
{
  auto &declared_type = symbol.type.find(ID_C_verilog_declared_type);
  if(declared_type.is_nil())
    return symbol.type;
  else
    return static_cast<const typet &>(declared_type);
}

exprt verilog_declared_value(
  const symbolt &symbol,
  const exprt &value,
  const namespacet &ns)
{
  auto &type = verilog_declared_type(symbol);

  // annotated?
  if(&type == &symbol.type)
    return value;

  if(!value.is_constant())
    return value;

  // events, reals and single bits: the same representation
  if(
    (value.type().id() == ID_unsignedbv &&
     (type.id() == ID_bv || type.id() == ID_floatbv)) ||
    (value.type().id() == ID_bool && type.id() == ID_bool))
  {
    return constant_exprt{to_constant_expr(value).get_value(), type};
  }

  return verilog_simplifier(from_bitvector(value, 0, type), ns);
}
