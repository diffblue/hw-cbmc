/*******************************************************************\

Module: Transition System represented by a Netlist

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "trans_to_netlist.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/ebmc_util.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

#include <ebmc/ebmc_error.h>
#include <solvers/flattening/boolbv_width.h>

#include "aig_prop.h"
#include "netlist.h"
#include "netlist_boolbv.h"
#include "netlist_properties.h"

#include <algorithm>
#include <vector>

/*******************************************************************\

   Class: convert_trans_to_netlistt

 Purpose:

\*******************************************************************/

class convert_trans_to_netlistt:public messaget
{
public:
  convert_trans_to_netlistt(
    symbol_table_baset &_symbol_table,
    netlistt &_dest,
    message_handlert &_message_handler)
    : messaget(_message_handler),
      symbol_table(_symbol_table),
      ns(_symbol_table),
      dest(_dest),
      aig_prop(dest, _message_handler),
      solver(ns, aig_prop, _message_handler, dest, dest.symbols)
  {
  }

  void operator()(
    const irep_idt &module,
    const transt &,
    const std::map<irep_idt, exprt> &properties);

protected:
  symbol_table_baset &symbol_table;
  const namespacet ns;
  netlistt &dest;
  aig_prop_constraintt aig_prop;
  netlist_boolbvt solver;

  literalt new_input();
  std::size_t input_counter = 0;
  irep_idt mode;

  class rhs_entryt
  {
  public:
    bool converted;
    exprt expr;
    bvt bv;
    std::size_t width = 0;

    rhs_entryt():converted(false)
    {
    }

    rhs_entryt(const exprt &_expr):converted(false), expr(_expr)
    {
    }
  };

  typedef std::list<rhs_entryt> rhs_listt;
  rhs_listt rhs_list;

  typedef std::list<exprt> constraint_listt;
  constraint_listt constraint_list;

  bvt invar_constraints, transition_constraints;

  class rhst
  {
  public:
    rhs_entryt *entry;
    std::size_t bit_number;

    rhst():entry(0)
    {
    }

    rhst(rhs_entryt &_entry, std::size_t _nr):entry(&_entry), bit_number(_nr)
    {
    }
  };

  class lhs_entryt
  {
  public:
    std::list<rhst> equal_to;
    bool converted, in_progress;
    literalt l;

    /// the variable, and the literal of the bit
    const netlist_symbolt *symbol = nullptr;
    literalt *bit = nullptr;

    lhs_entryt():converted(false), in_progress(false), l(const_literal(false))
    {
    }
  };

  typedef std::map<bv_varidt, lhs_entryt> lhs_mapt;
  lhs_mapt lhs_map;

  void add_constraint(const exprt &src);
  void add_equality(const equal_exprt &src);

  void add_equality_rec(
    const equal_exprt &src,
    const exprt &lhs,
    std::size_t lhs_from, std::size_t lhs_to,
    rhs_entryt &rhs_entry);

  void finalize_lhs(lhs_mapt::iterator);

  using lhs_dependenciest = std::vector<lhs_mapt::iterator>;

  void collect_lhs_rec(
    const exprt &expr,
    std::size_t from,
    std::size_t to,
    lhs_dependenciest &dependencies);

  void convert_constraints();

  void allocate_state_variables(netlistt &);
};

/*******************************************************************\

Function: convert_trans_to_netlistt::new_input

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

literalt convert_trans_to_netlistt::new_input()
{
  irep_idt id = "convert::input" + std::to_string(input_counter++);

  if(symbol_table.symbols.find(id)==symbol_table.symbols.end())
  {
    symbolt symbol{id, bool_typet(), mode};
    symbol.is_input=true;
    symbol.base_name="input";
    symbol_table.add(symbol);
  }

  auto &symbol = dest.symbols[id];
  symbol.kind = netlist_symbolt::kindt::INPUT;
  symbol.type = bool_typet{};
  symbol.bits = {dest.new_input(bv_varidt{id, 0})};
  return symbol.bits.front();
}

/*******************************************************************\

Function: convert_trans_to_netlistt::allocate_state_variables

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlistt::allocate_state_variables(netlistt &dest)
{
  // The bits of the other variables are set by finalize_lhs.
  for(auto &[identifier, symbol] : dest.symbols)
    for(std::size_t bit_nr = 0; bit_nr < symbol.bits.size(); bit_nr++)
    {
      const bv_varidt label{identifier, bit_nr};

      if(symbol.is_register())
        symbol.bits[bit_nr] = dest.new_register(label);
      else if(symbol.kind == netlist_symbolt::kindt::INPUT)
        symbol.bits[bit_nr] = dest.new_input(label);
    }
}

/*******************************************************************\

Function: convert_trans_to_netlistt::operator()

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlistt::operator()(
  const irep_idt &module,
  const transt &trans,
  const std::map<irep_idt, exprt> &properties)
{
  // setup
  lhs_map.clear();
  rhs_list.clear();
  constraint_list.clear();

  dest.symbols = netlist_symbols(symbol_table, module, trans);
  allocate_state_variables(dest);

  // setup lhs_map

  for(auto &[identifier, symbol] : dest.symbols)
  {
    for(std::size_t bit_nr = 0; bit_nr < symbol.bits.size(); bit_nr++)
    {
      lhs_entryt &entry = lhs_map[bv_varidt{identifier, bit_nr}];
      entry.symbol = &symbol;
      entry.bit = &symbol.bits[bit_nr];
    }
  }

  mode = ns.lookup(module).mode;

  // extract constraints from transition relation
  add_constraint(trans.invar());
  add_constraint(trans.trans());

  // do recursive conversion for LHSs
  for(lhs_mapt::iterator
      it=lhs_map.begin();
      it!=lhs_map.end();
      it++)
  {
    finalize_lhs(it);
  }

  // do the remaining transition constraints
  convert_constraints();

  dest.constraints.insert(
    dest.constraints.end(), invar_constraints.begin(), invar_constraints.end());

  dest.transition.insert(
    dest.transition.end(),
    transition_constraints.begin(),
    transition_constraints.end());

  // initial state
  dest.initial.push_back(solver.convert(trans.init()));

  // Properties. Any AIG node that this creates is picked up, like any other
  // node, by the pass below.
  convert_properties(properties, solver, dest);

  dest.label_nodes();
}

/*******************************************************************\

Function: convert_trans_to_netlistt::convert_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlistt::convert_constraints()
{
  invar_constraints.reserve(
    transition_constraints.size() + constraint_list.size());

  transition_constraints.reserve(
    transition_constraints.size()+constraint_list.size());

  for(constraint_listt::const_iterator
      it=constraint_list.begin();
      it!=constraint_list.end();
      it++)
  {
    literalt l = solver.convert(*it);

    // This goes by whether the constraint mentions the next state, not by
    // whether it is a conjunct of trans.trans(). A conjunct of an SMV TRANS
    // without next() is hence made an in-state constraint, although it is
    // a transition constraint of the design; see the KNOWNBUG test
    // regression/ebmc/BDD/trans_current_state1.
    if(has_subexpr(*it, ID_next_symbol))
      transition_constraints.push_back(l);
    else
      invar_constraints.push_back(l);
  }
}

/*******************************************************************\

Function: convert_trans_to_netlistt::finalize_lhs

  Inputs:

 Outputs:

 Purpose: Convert the definitions of the given LHS bit, after
          converting the definitions of all LHS bits that these
          depend on.

\*******************************************************************/

void convert_trans_to_netlistt::finalize_lhs(lhs_mapt::iterator root)
{
  // This is a depth-first traversal of the dependencies between the
  // LHS bits. It uses an explicit stack, as the depth of the traversal
  // is the length of the longest chain of combinational definitions,
  // e.g., the depth of an AIG, which may exceed the call stack.
  //
  // An LHS frame converts the definitions of an LHS bit, an RHS frame
  // converts an RHS. The constructors establish which of the two a frame
  // is, and the accessors check it.
  class framet
  {
  public:
    // an LHS frame, starting with the first definition of the bit
    explicit framet(lhs_mapt::iterator lhs_it)
      : _is_rhs(false),
        _lhs_it(lhs_it),
        _equal_to_it(lhs_it->second.equal_to.begin())
    {
    }

    // an RHS frame
    explicit framet(const rhst &rhs) : _is_rhs(true), _rhs(&rhs)
    {
    }

    bool is_rhs() const
    {
      return _is_rhs;
    }

    // LHS frames: the LHS bit, and the definition being converted
    lhs_mapt::iterator lhs_it() const
    {
      PRECONDITION(!_is_rhs);
      return _lhs_it;
    }

    std::list<rhst>::const_iterator &equal_to_it()
    {
      PRECONDITION(!_is_rhs);
      return _equal_to_it;
    }

    // RHS frames: the RHS, and the LHS bits it depends on
    const rhst &rhs() const
    {
      PRECONDITION(_is_rhs);
      return *_rhs;
    }

    bool &started()
    {
      PRECONDITION(_is_rhs);
      return _started;
    }

    bool &needs_conversion()
    {
      PRECONDITION(_is_rhs);
      return _needs_conversion;
    }

    lhs_dependenciest &dependencies()
    {
      PRECONDITION(_is_rhs);
      return _dependencies;
    }

    std::size_t &next_dependency()
    {
      PRECONDITION(_is_rhs);
      return _next_dependency;
    }

  private:
    bool _is_rhs;

    lhs_mapt::iterator _lhs_it;
    std::list<rhst>::const_iterator _equal_to_it;

    const rhst *_rhs = nullptr;
    bool _started = false, _needs_conversion = false;
    lhs_dependenciest _dependencies;
    std::size_t _next_dependency = 0;
  };

  std::vector<framet> stack;

  // the value of the RHS frame that was popped last
  literalt rhs_value;

  auto push_lhs = [this, &stack](lhs_mapt::iterator lhs_it)
  {
    lhs_entryt &lhs = lhs_it->second;

    if(lhs.converted)
      return;

    if(lhs.in_progress) // cycle found?
    {
      // The bit is read while it is being converted. The read yields an
      // unconstrained value rather than the placeholder.
      if(lhs.symbol->is_register())
      {
        // The next-state value of a latch, which is constrained to
        // equal its definition below.
        if(!dest.get_register(*lhs.bit).next.has_value())
          dest.set_next(*lhs.bit, dest.new_input());
      }
      else if(lhs.bit->is_constant())
        *lhs.bit = dest.new_input();
      return;
    }

    if(lhs.equal_to.empty()) // no definition?
    {
      // Every read of the bit needs to yield the same value.
      lhs.converted = true;

      if(lhs.symbol->is_register())
      {
        // there needs to be _something_ as next-state value,
        // make it a new input
        lhs.l = new_input();
        dest.set_next(*lhs.bit, lhs.l);
      }
      else if(lhs.symbol->is_net())
      {
        // there needs to be _something_ as value,
        // make it a new input
        lhs.l = *lhs.bit = new_input();
      }

      return;
    }

    // do the first definition by setting the node appropriately
    lhs.in_progress = true;

    stack.emplace_back(lhs_it);
    stack.emplace_back(lhs.equal_to.front());
  };

  push_lhs(root);

  while(!stack.empty())
  {
    // Note that pushing a frame invalidates this reference.
    framet &frame = stack.back();

    if(frame.is_rhs())
    {
      rhs_entryt &rhs_entry = *frame.rhs().entry;

      if(!frame.started())
      {
        frame.started() = true;

        // done already?
        frame.needs_conversion() = !rhs_entry.converted;

        // get all lhs symbols this depends on
        if(frame.needs_conversion())
        {
          collect_lhs_rec(
            rhs_entry.expr, 0, rhs_entry.width - 1, frame.dependencies());
        }
      }

      if(frame.next_dependency() < frame.dependencies().size())
      {
        push_lhs(frame.dependencies()[frame.next_dependency()++]);
        continue;
      }

      if(frame.needs_conversion())
      {
        rhs_entry.converted = true;

        // now we can convert
        rhs_entry.bv = solver.convert_bv(rhs_entry.expr);

        DATA_INVARIANT(
          rhs_entry.bv.size() == rhs_entry.width, "bit-width match");
      }

      DATA_INVARIANT(
        frame.rhs().bit_number < rhs_entry.bv.size(), "bit index in range");
      rhs_value = rhs_entry.bv[frame.rhs().bit_number];
      stack.pop_back();
    }
    else
    {
      // the RHS frame for frame.equal_to_it() has been popped
      lhs_entryt &lhs = frame.lhs_it()->second;

      if(frame.equal_to_it() == lhs.equal_to.begin())
      {
        lhs.l = rhs_value;

        if(lhs.symbol->is_register())
        {
          // Was the next-state value read while it was converted? Then
          // the value that was read must equal the definition.
          const auto next = dest.get_register(*lhs.bit).next;
          if(next.has_value())
            transition_constraints.push_back(aig_prop.lequal(*next, lhs.l));

          dest.set_next(*lhs.bit, lhs.l);
        }
        else
          *lhs.bit = lhs.l;

        lhs.converted = true;
        lhs.in_progress = false;
      }
      else
      {
        // An additional constraint. Unless it refers to the next state,
        // it must hold in every state, including one that has no
        // successor, and is hence an invariant constraint.
        // Lean model, in lean/bdd_engine/BddEngine:
        //   Proof/Unwind.lean: moveToTrans, Misplaced.in_state_matters
        const auto l = aig_prop.lequal(lhs.l, rhs_value);
        if(
          lhs.symbol->is_register() ||
          has_subexpr(lhs.equal_to.begin()->entry->expr, ID_next_symbol) ||
          has_subexpr(frame.equal_to_it()->entry->expr, ID_next_symbol))
        {
          transition_constraints.push_back(l);
        }
        else
          invar_constraints.push_back(l);
      }

      if(++frame.equal_to_it() == lhs.equal_to.end())
        stack.pop_back();
      else
        stack.emplace_back(*frame.equal_to_it());
    }
  }
}

/*******************************************************************\

Function: convert_trans_to_netlistt::collect_lhs_rec

  Inputs:

 Outputs:

 Purpose: Collect the LHS bits for bits [from, to] of the given
          expression, in the order in which they need to be
          finalized.

\*******************************************************************/

void convert_trans_to_netlistt::collect_lhs_rec(
  const exprt &expr,
  std::size_t from,
  std::size_t to,
  lhs_dependenciest &dependencies)
{
  PRECONDITION(from <= to);

  if(expr.id()==ID_symbol)
  {
    auto identifier = to_symbol_expr(expr).identifier();

    for(std::size_t bit_nr = from; bit_nr <= to; bit_nr++)
    {
      bv_varidt bv_varid{identifier, bit_nr};
      lhs_mapt::iterator it=lhs_map.find(bv_varid);

      if(it==lhs_map.end())
        throw ebmc_errort{} << "lhs_rec: failed to find `"
                            << bv_varid.as_string() << "' in lhs_map";

      // we only need to do wires and outputs
      if(!it->second.symbol->is_net())
        return;

      dependencies.push_back(it);
    }

    return;
  }
  else if(expr.id() == ID_next_symbol)
  {
    // The next-state value of a latch is given by its definition,
    // which needs to be converted first.
    auto identifier = expr.get(ID_identifier);

    for(std::size_t bit_nr = from; bit_nr <= to; bit_nr++)
    {
      bv_varidt bv_varid{identifier, bit_nr};
      lhs_mapt::iterator it = lhs_map.find(bv_varid);

      if(it == lhs_map.end())
        throw ebmc_errort{} << "lhs_rec: failed to find `"
                            << bv_varid.as_string() << "' in lhs_map";

      if(!it->second.symbol->is_register())
        return;

      dependencies.push_back(it);
    }

    return;
  }

  boolbv_widtht boolbv_width(ns);

  // An expression that rearranges the bits of its operands, e.g., a select
  // with a constant index, depends on the bits of the operands that it
  // takes. The conversion converts only these (netlist_boolbvt).
  auto slices = netlist_rearranged_bits(expr, from, to, boolbv_width);

  if(slices.has_value())
  {
    for(auto &slice : *slices)
    {
      if(slice.expr != nullptr)
        collect_lhs_rec(*slice.expr, slice.from, slice.to, dependencies);
    }

    return;
  }

  // default
  forall_operands(it, expr)
  {
    // natural/integer-typed expressions do not contain symbols, and hence,
    // do not need to be recursed into.
    if(it->type().id() == ID_natural || it->type().id() == ID_integer)
      continue;

    std::size_t width=boolbv_width(it->type());

    if(width==0)
      continue;

    collect_lhs_rec(*it, 0, width - 1, dependencies);
  }
}

/*******************************************************************\

Function: convert_trans_to_netlistt::add_equality

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlistt::add_equality(const equal_exprt &src)
{
  const exprt &lhs=src.lhs();
  const exprt &rhs=src.rhs();

  // A concatenation on the right-hand side is split into one equality per
  // operand, on the corresponding bits of the left-hand side. The bits of
  // the left-hand side are converted on demand, by converting the entire
  // right-hand side that defines them. Without the split, a wire whose
  // slices are defined in terms of other slices of the same wire, e.g.,
  // v == { v[1:0] + 1, 2'b01 }, would appear to depend on itself.
  {
    const exprt *concat = &rhs;

    // look through a typecast between bit-vector types of the same width
    if(
      concat->id() == ID_typecast &&
      can_cast_type<bitvector_typet>(concat->type()) &&
      can_cast_type<bitvector_typet>(to_typecast_expr(*concat).op().type()) &&
      to_bitvector_type(concat->type()).get_width() ==
        to_bitvector_type(to_typecast_expr(*concat).op().type()).get_width())
    {
      concat = &to_typecast_expr(*concat).op();
    }

    boolbv_widtht boolbv_width(ns);

    // The operands of a concatenation are most significant first;
    // the elements of an array constructor are element 0 first.
    const bool is_concat = concat->id() == ID_concatenation;
    const bool is_array = concat->id() == ID_array;

    // Only split when every operand is a bitvector or Boolean; the bit
    // layout of struct and nested-array elements is left to the
    // unsplit conversion.
    const bool simple_operands =
      (is_concat || is_array) &&
      std::all_of(
        concat->operands().begin(),
        concat->operands().end(),
        [](const exprt &op)
        {
          return can_cast_type<bitvector_typet>(op.type()) ||
                 op.type().id() == ID_bool;
        });

    if(
      simple_operands && concat->operands().size() >= 2 &&
      boolbv_width(lhs.type()) == boolbv_width(concat->type()) &&
      boolbv_width(lhs.type()) != 0)
    {
      std::size_t offset = is_concat ? boolbv_width(concat->type()) : 0;

      for(auto &op : concat->operands())
      {
        auto op_width = boolbv_width(op.type());
        if(op_width == 0)
          continue;

        if(is_concat)
          offset -= op_width;

        exprt lhs_part;

        // Simplify, to resolve selects of the wire with constant indices,
        // e.g., (v >> (2 - 1) * 2)[1:0], into extracts of the bits they
        // read, which the dependency analysis of the wire's bits needs.
        exprt rhs_part = simplify_expr(op, ns);

        if(op.type().id() == ID_bool)
        {
          lhs_part =
            extractbit_exprt{lhs, from_integer(offset, integer_typet{})};
        }
        else
        {
          auto part_type = unsignedbv_typet{op_width};
          lhs_part = extractbits_exprt{
            lhs, from_integer(offset, integer_typet{}), part_type};
          rhs_part = typecast_exprt::conditional_cast(rhs_part, part_type);
        }

        add_equality(equal_exprt{std::move(lhs_part), std::move(rhs_part)});

        if(is_array)
          offset += op_width;
      }

      return;
    }
  }

  rhs_list.push_back(rhs_entryt(rhs));
  rhs_entryt &rhs_entry=rhs_list.back();

  boolbv_widtht boolbv_width(ns);
  rhs_entry.width=boolbv_width(rhs.type());

  if(rhs_entry.width==0)
  {
    constraint_list.push_back(src);
    return;
  }

  DATA_INVARIANT(rhs_entry.width != 0, "no empty entries");

  std::size_t lhs_width=boolbv_width(lhs.type());

  DATA_INVARIANT(lhs_width == rhs_entry.width, "bit-width match");

  add_equality_rec(src, lhs, 0, lhs_width-1, rhs_entry);
}

/*******************************************************************\

Function: convert_trans_to_netlistt::add_equality_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlistt::add_equality_rec(
  const equal_exprt &src,
  const exprt &lhs,
  std::size_t lhs_from, std::size_t lhs_to,
  rhs_entryt &rhs_entry)
{
  PRECONDITION(lhs_from <= lhs_to);

  if(lhs.id()==ID_next_symbol ||
     lhs.id()==ID_symbol)
  {
    bool next=lhs.id()==ID_next_symbol;
    auto identifier = lhs.get(ID_identifier);

    for(std::size_t bit_nr = lhs_from; bit_nr != (lhs_to + 1); bit_nr++)
    {
      bv_varidt bv_varid{identifier, bit_nr};
      lhs_mapt::iterator it=
        lhs_map.find(bv_varid);

      if(it==lhs_map.end())
        throw ebmc_errort{} << "add_equality_rec: failed to find `"
                            << bv_varid.as_string() << "' in lhs_map";

      lhs_entryt &lhs_entry=it->second;
      const auto &symbol = *lhs_entry.symbol;

      if((next && !symbol.is_register()) || (!next && !symbol.is_net()))
      {
        // give up
        constraint_list.push_back(src);
        return;
      }

      std::size_t rhs_bit_nr=bv_varid.bit_nr-lhs_from;
      lhs_entry.equal_to.push_back(rhst(rhs_entry, rhs_bit_nr));
    }
  }
  else if(lhs.id()==ID_extractbit)
  {
    PRECONDITION(lhs_to == lhs_from);

    mp_integer i;
    if(to_integer_non_constant(to_extractbit_expr(lhs).index(), i))
      PRECONDITION(false);

    lhs_from = lhs_from + i.to_ulong();
    add_equality_rec(
      src, to_extractbit_expr(lhs).src(), lhs_from, lhs_from, rhs_entry);
  }
  else if(lhs.id()==ID_extractbits)
  {
    mp_integer index;

    if(to_integer_non_constant(to_extractbits_expr(lhs).index(), index))
      throw std::string("failed to convert extractbits index");

    boolbv_widtht boolbv_width(ns);

    const auto width = boolbv_width(lhs.type());

    DATA_INVARIANT(width != 0, "add_equality_rec got zero-width bit-vector");

    DATA_INVARIANT(
      lhs_to - lhs_from < width, "add_equality_rec range within extract");

    std::size_t new_lhs_from = lhs_from + index.to_ulong();
    std::size_t new_lhs_to = lhs_to + index.to_ulong();

    add_equality_rec(
      src, to_extractbits_expr(lhs).src(), new_lhs_from, new_lhs_to, rhs_entry);
  }
  else
    constraint_list.push_back(src);
}

/*******************************************************************\

Function: convert_trans_to_netlistt::add_constraint

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlistt::add_constraint(const exprt &src)
{
  if(src.id()==ID_equal)
  {
    add_equality(to_equal_expr(src));
  }
  else if(src.id()==ID_and)
  {
    forall_operands(it, src)
      add_constraint(*it);
  }
  else
    constraint_list.push_back(src);
}

/*******************************************************************\

Function: convert_trans_to_netlist

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void convert_trans_to_netlist(
  symbol_table_baset &symbol_table,
  const irep_idt &module,
  const transt &trans_expr,
  const std::map<irep_idt, exprt> &properties,
  netlistt &dest,
  message_handlert &message_handler)
{
  convert_trans_to_netlistt c(symbol_table, dest, message_handler);

  c(module, trans_expr, properties);
}
