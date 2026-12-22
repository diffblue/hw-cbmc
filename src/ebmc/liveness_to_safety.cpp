/*******************************************************************\

Module: Liveness to Safety Translation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Liveness to Safety Translation

#include "liveness_to_safety.h"

#include <util/invariant.h>
#include <util/namespace.h>

#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/sva_expr.h>

#include "ebmc_error.h"

#include <optional>

// Using terminology from
// https://fmv.jku.at/papers/BiereArthoSchuppan-FMICS02.pdf

class liveness_to_safetyt
{
public:
  liveness_to_safetyt(
    transition_systemt &_transition_system,
    ebmc_propertiest &_properties)
    : transition_system(_transition_system), properties(_properties)
  {
  }

  void operator()();

protected:
  transition_systemt &transition_system;
  ebmc_propertiest &properties;

  std::vector<symbol_exprt> state_vars;

  using propertyt = ebmc_propertiest::propertyt;

  void translate_property(propertyt &);
  void translate_fairness(propertyt &);
  symbol_exprt create_live_variable(irep_idt identifier, const exprt &found);
  symbol_exprt create_bad_variable(irep_idt identifier, const exprt &q);

  // The 'live' variables of the fairness assumptions.
  exprt::operandst fairness_conditions;

  static symbol_exprt loop_variable(const symbol_exprt &symbol_expr)
  {
    return symbol_exprt{
      id2string(symbol_expr.identifier()) + "#loop", symbol_expr.type()};
  }

  exprt state_is_loop() const
  {
    exprt::operandst conjuncts;

    for(auto &var : state_vars)
      conjuncts.push_back(equal_exprt(var, loop_variable(var)));

    return conjunction(std::move(conjuncts));
  }

  exprt next_loop_is_loop() const
  {
    exprt::operandst conjuncts;

    for(auto &var : state_vars)
      conjuncts.push_back(
        equal_exprt(next_symbol_exprt{loop_variable(var)}, loop_variable(var)));

    return conjunction(std::move(conjuncts));
  }

  exprt next_loop_is_state() const
  {
    exprt::operandst conjuncts;

    for(auto &var : state_vars)
      conjuncts.push_back(
        equal_exprt(next_symbol_exprt{loop_variable(var)}, var));

    return conjunction(std::move(conjuncts));
  }

  static symbol_exprt saved_symbol()
  {
    const static symbol_exprt expr("liveness-to-safety::saved", bool_typet());
    return expr;
  }

  static symbol_exprt save_symbol()
  {
    const static symbol_exprt expr("liveness-to-safety::save", bool_typet());
    return expr;
  }

  static symbol_exprt looped_symbol()
  {
    const static symbol_exprt expr("liveness-to-safety::looped", bool_typet());
    return expr;
  }

  static symbol_exprt live_symbol(irep_idt identifier)
  {
    return symbol_exprt(id2string(identifier) + "#live", bool_typet());
  }

  static symbol_exprt bad_symbol(irep_idt identifier)
  {
    return symbol_exprt(id2string(identifier) + "#bad", bool_typet());
  }

  /// looped ∧ fair, i.e., the current state closes a loop
  /// on which all fairness assumptions were observed.
  exprt fair_loop() const
  {
    exprt::operandst conjuncts = {looped_symbol()};

    for(auto &fairness_condition : fairness_conditions)
      conjuncts.push_back(fairness_condition);

    return conjunction(conjuncts);
  }
};

/// The parts of a property that the translation handles.
struct obligationt
{
  enum class kindt
  {
    GF,    // G F p, i.e., p holds infinitely often
    FG,    // F G p, i.e., p holds from some point onwards
    SAFETY // G p
  } kind;
  exprt p; // a state predicate
};

static bool is_always(const exprt &expr)
{
  return expr.id() == ID_sva_always || expr.id() == ID_G;
}

static bool is_eventually(const exprt &expr)
{
  return expr.id() == ID_sva_s_eventually || expr.id() == ID_F;
}

static const exprt &unary_op(const exprt &expr)
{
  return to_unary_expr(expr).op();
}

/// Matches G F p, F G p, G F G p and G p, for a state predicate p,
/// in their LTL and SVA forms, and the CTL AG p.
static std::optional<obligationt> obligation(const exprt &expr)
{
  using kindt = obligationt::kindt;

  auto state_predicate = [](const exprt &p) -> std::optional<exprt>
  {
    if(has_temporal_operator(p))
      return {};
    else
      return p;
  };

  if(is_always(expr))
  {
    auto &op = unary_op(expr);

    if(is_eventually(op))
    {
      auto &op_op = unary_op(op);

      // G F G p is equivalent to F G p
      if(is_always(op_op))
      {
        if(auto p = state_predicate(unary_op(op_op)))
          return obligationt{kindt::FG, *p};
      }
      else if(auto p = state_predicate(op_op))
        return obligationt{kindt::GF, *p};
    }
    else if(auto p = state_predicate(op))
      return obligationt{kindt::SAFETY, *p};
  }
  else if(is_eventually(expr) && is_always(unary_op(expr)))
  {
    if(auto p = state_predicate(unary_op(unary_op(expr))))
      return obligationt{kindt::FG, *p};
  }
  else if(expr.id() == ID_AG)
  {
    if(auto p = state_predicate(to_AG_expr(expr).op()))
      return obligationt{kindt::SAFETY, *p};
  }

  return {};
}

/// Splits the property into a conjunction of obligations,
/// or returns {} if one of the conjuncts is not supported.
static std::optional<std::vector<obligationt>> obligations(const exprt &expr)
{
  if(expr.id() == ID_and || expr.id() == ID_sva_and)
  {
    std::vector<obligationt> result;
    for(auto &op : expr.operands())
    {
      auto op_obligations = obligations(op);
      if(!op_obligations.has_value())
        return {};
      result.insert(
        result.end(), op_obligations->begin(), op_obligations->end());
    }
    return result;
  }
  else if(auto o = obligation(expr))
    return std::vector<obligationt>{*o};
  else
    return {};
}

static bool is_liveness(const std::vector<obligationt> &obligations)
{
  for(auto &o : obligations)
    if(o.kind != obligationt::kindt::SAFETY)
      return true;
  return false;
}

/// returns true iff the given property is a fairness assumption G F p
static bool is_fairness(const exprt &expr)
{
  auto o = obligation(expr);
  return o.has_value() && o->kind == obligationt::kindt::GF;
}

/// returns true iff the given assumption can be used as-is,
/// without liveness-to-safety translation
static bool assumption_supported_natively(const exprt &expr)
{
  if(!has_temporal_operator(expr))
    return true;

  if(
    expr.id() == ID_sva_always &&
    !has_temporal_operator(to_sva_always_expr(expr).op()))
  {
    return true;
  }

  return false;
}

static bool have_supported_property(const ebmc_propertiest &properties)
{
  for(auto &property : properties.properties)
    if(property.is_unknown())
    {
      auto o = obligations(property.normalized_expr);
      if(o.has_value() && is_liveness(*o))
        return true;
    }

  return false;
}

void liveness_to_safetyt::operator()()
{
  // Do we have a supported property?
  if(!have_supported_property(properties))
    return; // no

  // gather the state variables
  state_vars = transition_system.state_variables();

  const namespacet ns(transition_system.symbol_table);

  // create 'loop' shadow symbols for the state variables
  for(auto &symbol_expr : state_vars)
  {
    auto &var_symbol = ns.lookup(symbol_expr);

    auxiliary_symbolt loop_symbol{
      loop_variable(symbol_expr).identifier(),
      var_symbol.type,
      var_symbol.mode};

    loop_symbol.is_state_var = true;
    loop_symbol.module = var_symbol.module;
    loop_symbol.base_name = id2string(var_symbol.base_name) + "#loop";

    auto result = transition_system.symbol_table.insert(std::move(loop_symbol));
    CHECK_RETURN(result.second);
  }

  // create 'save' symbol (an input)
  {
    auxiliary_symbolt save_symbol{
      this->save_symbol().identifier(),
      this->save_symbol().type(),
      transition_system.main_symbol->mode};

    save_symbol.is_input = true;
    save_symbol.module = transition_system.main_symbol->module;
    save_symbol.base_name = "save";

    auto result = transition_system.symbol_table.insert(std::move(save_symbol));
    CHECK_RETURN(result.second);
  }

  // create 'saved' symbol (a state variable)
  {
    auxiliary_symbolt saved_symbol{
      this->saved_symbol().identifier(),
      this->saved_symbol().type(),
      transition_system.main_symbol->mode};

    saved_symbol.is_state_var = true;
    saved_symbol.module = transition_system.main_symbol->module;
    saved_symbol.base_name = "saved";

    auto result =
      transition_system.symbol_table.insert(std::move(saved_symbol));
    CHECK_RETURN(result.second);
  }

  // initial-state constraint for 'saved' variable
  auto saved_init = equal_exprt{saved_symbol(), false_exprt()};

  // next-state constraint for 'saved' variable
  // saved' := saved ∨ save
  auto saved_trans = equal_exprt{
    next_symbol_exprt{saved_symbol()}, or_exprt{saved_symbol(), save_symbol()}};

  // Rule out (save ∧ saved)
  auto save_invar =
    implies_exprt{symbol_exprt{save_symbol()}, not_exprt{saved_symbol()}};

  // next-state constraint for 'loop' variables
  // save ? loop'=state : loop'=loop
  // The paper uses
  // (save ∧ ¬saved) ? loop'=state : loop'=loop
  // but we have a constraint save → ¬saved to rule out the case (save ∧ saved).
  auto loop_trans = if_exprt{
    and_exprt{save_symbol(), not_exprt{saved_symbol()}},
    next_loop_is_state(),
    next_loop_is_loop()};

  // create the 'looped' symbol, a wire
  {
    auxiliary_symbolt looped_symbol{
      this->looped_symbol().identifier(),
      this->looped_symbol().type(),
      transition_system.main_symbol->mode};

    looped_symbol.is_state_var = false;
    looped_symbol.module = transition_system.main_symbol->module;

    auto result =
      transition_system.symbol_table.insert(std::move(looped_symbol));
    CHECK_RETURN(result.second);
  }

  // in-state constraint for 'looped' variable
  // looped := (saved ∧ state=loop)
  auto looped_invar = equal_exprt{
    this->looped_symbol(), and_exprt(saved_symbol(), state_is_loop())};

  transition_system.trans_expr.init() =
    conjunction({transition_system.trans_expr.init(), std::move(saved_init)});

  transition_system.trans_expr.invar() = conjunction(
    {transition_system.trans_expr.invar(),
     std::move(save_invar),
     std::move(looped_invar)});

  transition_system.trans_expr.trans() = conjunction(
    {transition_system.trans_expr.trans(),
     std::move(saved_trans),
     std::move(loop_trans)});

  // Translate the assumptions first; this sets up the fairness
  // conditions, which are needed for the translation of the
  // asserted properties.
  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || !property.is_assumed())
      continue;

    if(is_fairness(property.normalized_expr))
    {
      // A fairness assumption GFp.
      translate_fairness(property);
    }
    else if(!assumption_supported_natively(property.normalized_expr))
    {
      throw ebmc_errort().with_location(property.location)
        << "no liveness-to-safety translation for assumption "
        << property.description;
    }
  }

  // Now translate the asserted properties.
  // Properties that are already marked as unsupported are skipped.
  for(auto &property : properties.properties)
  {
    if(!property.is_unknown())
      continue;

    translate_property(property);
  }
}

symbol_exprt liveness_to_safetyt::create_live_variable(
  irep_idt identifier,
  const exprt &found)
{
  auto live = live_symbol(identifier);

  // create the 'live' symbol, one for each liveness obligation
  {
    auxiliary_symbolt live_symbol{
      live.identifier(), live.type(), transition_system.main_symbol->mode};

    live_symbol.is_state_var = true;
    live_symbol.module = transition_system.main_symbol->module;

    auto result = transition_system.symbol_table.insert(std::move(live_symbol));
    CHECK_RETURN(result.second);
  }

  // Initial-state constraint for 'live' variable.
  auto live_init = equal_exprt{live, false_exprt()};

  transition_system.trans_expr.init() =
    conjunction({transition_system.trans_expr.init(), std::move(live_init)});

  // Next-state constraint for 'live' variable.
  // The paper uses live' := live ∨ found, which is for F found,
  // but we use (live ∧ ¬save) ∨ found, to get GF found.
  // Hence, 'live' holds in a state t after the saved state s iff
  // 'found' holds in one of the states s, ..., t-1, which are the
  // states on the loop when t closes it.
  auto live_trans = equal_exprt{
    next_symbol_exprt{live},
    or_exprt{and_exprt{live, not_exprt{save_symbol()}}, found}};

  transition_system.trans_expr.trans() =
    conjunction({transition_system.trans_expr.trans(), std::move(live_trans)});

  return live;
}

symbol_exprt
liveness_to_safetyt::create_bad_variable(irep_idt identifier, const exprt &q)
{
  auto bad = bad_symbol(identifier);

  // create the 'bad' symbol
  {
    auxiliary_symbolt bad_symbol{
      bad.identifier(), bad.type(), transition_system.main_symbol->mode};

    bad_symbol.is_state_var = true;
    bad_symbol.module = transition_system.main_symbol->module;

    auto result = transition_system.symbol_table.insert(std::move(bad_symbol));
    CHECK_RETURN(result.second);
  }

  // 'bad' holds in state t iff ¬q holds in one of the states 0, ..., t-1.
  // bad := false, bad' := bad ∨ ¬q
  auto bad_init = equal_exprt{bad, false_exprt()};

  transition_system.trans_expr.init() =
    conjunction({transition_system.trans_expr.init(), std::move(bad_init)});

  auto bad_trans =
    equal_exprt{next_symbol_exprt{bad}, or_exprt{bad, not_exprt{q}}};

  transition_system.trans_expr.trans() =
    conjunction({transition_system.trans_expr.trans(), std::move(bad_trans)});

  return bad;
}

void liveness_to_safetyt::translate_fairness(propertyt &property)
{
  auto &p = unary_op(unary_op(property.normalized_expr));

  // The 'live' variable is added as a premise to the translation
  // of the asserted properties, via fair_loop().
  fairness_conditions.push_back(create_live_variable(property.name, p));

  // The assumption is now folded into the asserted properties,
  // and must not constrain the translated model itself: enforcing
  // G (looped → live) at every step would exclude loops that are
  // revisited before all fairness conditions have been observed.
  // We use G true, which is a safety assumption that all engines,
  // including IC3, accept.
  property.normalized_expr = sva_always_exprt{true_exprt{}};
}

void liveness_to_safetyt::translate_property(propertyt &property)
{
  auto obligations = ::obligations(property.normalized_expr);

  if(!obligations.has_value())
  {
    throw ebmc_errort().with_location(property.location)
      << "no liveness-to-safety translation for " << property.description;
  }

  // The obligations become the conjuncts of a single safety property
  // G (c_1 ∧ ... ∧ c_n).
  exprt::operandst conjuncts;

  for(std::size_t i = 0; i < obligations->size(); i++)
  {
    auto &o = (*obligations)[i];

    // a name for the auxiliary variables of this obligation
    const irep_idt identifier =
      obligations->size() == 1
        ? property.name
        : irep_idt{id2string(property.name) + "#" + std::to_string(i + 1)};

    switch(o.kind)
    {
    case obligationt::kindt::GF:
    {
      // A counterexample to G F p is a fair loop on which p
      // does not hold.
      // G (looped ∧ fair → live), where live tracks p.
      auto live = create_live_variable(identifier, o.p);
      conjuncts.push_back(implies_exprt{fair_loop(), live});
      break;
    }

    case obligationt::kindt::FG:
    {
      // A counterexample to F G p is a fair loop on which ¬p
      // holds in some state.
      // G (looped ∧ fair → ¬live), where live tracks ¬p.
      auto live = create_live_variable(identifier, not_exprt{o.p});
      conjuncts.push_back(implies_exprt{fair_loop(), not_exprt{live}});
      break;
    }

    case obligationt::kindt::SAFETY:
      if(fairness_conditions.empty())
      {
        // G p is kept as is.
        conjuncts.push_back(o.p);
      }
      else
      {
        // A counterexample to G p must be a fair path: a state with ¬p,
        // followed by a fair loop.
        // G (looped ∧ fair → ¬bad), where 'bad' records ¬p.
        auto bad = create_bad_variable(identifier, o.p);
        conjuncts.push_back(implies_exprt{fair_loop(), not_exprt{bad}});
      }
      break;
    }
  }

  property.normalized_expr = sva_always_exprt{conjunction(conjuncts)};
}

void liveness_to_safety(
  transition_systemt &transition_system,
  ebmc_propertiest &properties)
{
  liveness_to_safetyt{transition_system, properties}();
}
