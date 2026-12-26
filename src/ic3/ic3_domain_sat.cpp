/*******************************************************************\

Module: Domain-Restricting CDCL Solver for IC3

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "ic3_domain_sat.h"

#include <util/invariant.h>

#include <algorithm>
#include <cmath>
#include <cstring>
#include <sstream>

// ------------------------------------------------------------------
// heap

void ic3_domain_satt::heapt::up(std::size_t i)
{
  unsigned v = heap[i];
  double a = (*act)[v];
  while(i > 0)
  {
    std::size_t parent = (i - 1) >> 1;
    if((*act)[heap[parent]] >= a)
      break;
    heap[i] = heap[parent];
    index[heap[i]] = (int)i;
    i = parent;
  }
  heap[i] = v;
  index[v] = (int)i;
}

void ic3_domain_satt::heapt::down(std::size_t i)
{
  unsigned v = heap[i];
  double a = (*act)[v];
  const std::size_t n = heap.size();
  while(true)
  {
    std::size_t child = 2 * i + 1;
    if(child >= n)
      break;
    if(child + 1 < n && (*act)[heap[child + 1]] > (*act)[heap[child]])
      child++;
    if((*act)[heap[child]] <= a)
      break;
    heap[i] = heap[child];
    index[heap[i]] = (int)i;
    i = child;
  }
  heap[i] = v;
  index[v] = (int)i;
}

void ic3_domain_satt::heapt::insert(unsigned v)
{
  grow(v + 1);
  if(index[v] >= 0)
    return;
  heap.push_back(v);
  index[v] = (int)heap.size() - 1;
  up(heap.size() - 1);
}

unsigned ic3_domain_satt::heapt::pop()
{
  unsigned v = heap[0];
  index[v] = -1;
  unsigned last = heap.back();
  heap.pop_back();
  if(!heap.empty())
  {
    heap[0] = last;
    index[last] = 0;
    down(0);
  }
  return v;
}

void ic3_domain_satt::heapt::increase(unsigned v)
{
  if(contains(v))
    up((std::size_t)index[v]);
}

void ic3_domain_satt::heapt::clear()
{
  for(auto v : heap)
    index[v] = -1;
  heap.clear();
}

// ------------------------------------------------------------------
// construction

ic3_domain_satt::ic3_domain_satt(std::shared_ptr<const ic3_gatest> _gates)
  : gates(std::move(_gates))
{
  perm_heap.act = &activity;
  query_heap.act = &activity;
  const char *c = getenv("EBMC_IC3_SAT_CHECK");
  check = c != nullptr && *c == '1';
}

ic3_domain_satt::~ic3_domain_satt() = default;

void ic3_domain_satt::grow_vars(std::size_t n)
{
  if(n <= nvars)
    return;
  nvars = n;
  val.resize(2 * n, 0);
  watches.resize(2 * n);
  dirty.resize(2 * n, 0);
  failed_stamp.resize(2 * n, 0);
  level.resize(n, 0);
  reason.resize(n, CREF_NONE);
  activity.resize(n, 0.0);
  phase.resize(n, 0);
  seen.resize(n, 0);
  is_act.resize(n, 0);
  dom.resize(n, 0);
  perm_dec.resize(n, 0);
  free_stamp.resize(n, 0);
  free_value.resize(n, 0);
  temp_of_act.resize(n, 0);
  perm_heap.grow(n);
  query_heap.grow(n);
}

void ic3_domain_satt::set_no_variables(std::size_t n)
{
  std::size_t old = nvars;
  grow_vars(n);
  // decide_all applies to the variables created later, too
  if(full)
    for(std::size_t v = old; v < n; v++)
      perm_add((unsigned)v);
}

void ic3_domain_satt::decide_all()
{
  backtrack(0);
  model_valid = false;
  full = true;
  for(unsigned v = 0; v < nvars; v++)
  {
    if(is_act[v])
      continue;
    dom[v] = PERMANENT;
    if(!perm_dec[v])
    {
      perm_dec[v] = 1;
      if(val[2 * v] == 0)
        perm_heap.insert(v);
    }
  }
}

// ------------------------------------------------------------------
// clauses

ic3_domain_satt::creft ic3_domain_satt::alloc_clause(
  const std::vector<litt> &lits,
  bool learnt,
  unsigned lbd)
{
  PRECONDITION(lits.size() >= 2);
  creft c = (creft)mem.size();
  INVARIANT(c < BINARY_FLAG, "clause arena overflow");
  mem.push_back((uint32_t)lits.size());
  mem.push_back((learnt ? F_LEARNT : 0) | (std::min(lbd, 0xffffffu) << 8));
  mem.push_back(0);
  mem.insert(mem.end(), lits.begin(), lits.end());
  cact(c) = 0.0f;
  return c;
}

void ic3_domain_satt::attach(creft c)
{
  litt *lits = clits(c);
  creft w = csize(c) == 2 ? (c | BINARY_FLAG) : c;
  watches[lits[0]].push_back({w, lits[1]});
  watches[lits[1]].push_back({w, lits[0]});
}

void ic3_domain_satt::delete_clause(creft c)
{
  if(cflags(c) & F_DELETED)
    return;
  cflags(c) |= F_DELETED;
  wasted += 3 + csize(c);
  litt *lits = clits(c);
  for(int k = 0; k < 2; k++)
    if(!dirty[lits[k]])
    {
      dirty[lits[k]] = 1;
      dirty_lits.push_back(lits[k]);
    }
}

void ic3_domain_satt::clean_watches()
{
  for(auto l : dirty_lits)
  {
    auto &ws = watches[l];
    ws.erase(
      std::remove_if(
        ws.begin(),
        ws.end(),
        [this](const watchert &w)
        { return (cflags(w.cref & ~BINARY_FLAG) & F_DELETED) != 0; }),
      ws.end());
    dirty[l] = 0;
  }
  dirty_lits.clear();
}

/// Removes the literals that are false at level 0 and duplicates.
/// Returns false if the clause is satisfied at level 0 or a tautology.
bool ic3_domain_satt::simplify_clause(const bvt &clause, std::vector<litt> &out)
{
  out.clear();
  for(auto l : clause)
  {
    if(l.is_true())
      return false;
    if(l.is_false())
      continue;
    PRECONDITION(l.var_no() < nvars);
    litt p = l.get();
    if(val[p] == 1)
      return false;
    if(val[p] == -1)
      continue;
    out.push_back(p);
  }
  std::sort(out.begin(), out.end());
  out.erase(std::unique(out.begin(), out.end()), out.end());
  for(std::size_t i = 1; i < out.size(); i++)
    if(out[i] == (out[i - 1] ^ 1))
      return false;
  return true;
}

void ic3_domain_satt::add_permanent(const bvt &clause, bool is_gate)
{
  if(check)
    check_clauses.push_back(clause);
  backtrack(0);
  model_valid = false;
  if(!ok)
    return;
  std::vector<litt> lits;
  if(!simplify_clause(clause, lits))
    return;
  if(!is_gate)
    for(auto p : lits)
      perm_add(var(p));
  if(lits.empty())
  {
    ok = false;
    return;
  }
  if(lits.size() == 1)
  {
    enqueue(lits[0], CREF_NONE);
    if(propagate() != CREF_NONE)
      ok = false;
    return;
  }
  num_permanent_lits += lits.size();
  attach(alloc_clause(lits, false, 0));
}

void ic3_domain_satt::add_clause(const bvt &clause)
{
  add_permanent(clause, false);
}

void ic3_domain_satt::add_gate_clause(const bvt &clause)
{
  add_permanent(clause, true);
}

literalt ic3_domain_satt::add_temporary_clause(const bvt &clause)
{
  backtrack(0);
  model_valid = false;

  unsigned act;
  if(!free_acts.empty())
  {
    act = free_acts.back();
    free_acts.pop_back();
  }
  else
  {
    act = (unsigned)nvars;
    grow_vars(nvars + 1);
    is_act[act] = 1;
  }
  activity[act] = 0;
  phase[act] = 1;

  std::size_t slot = temporaries.size();
  for(std::size_t i = 0; i < temporaries.size(); i++)
    if(!temporaries[i].live)
    {
      slot = i;
      break;
    }
  if(slot == temporaries.size())
    temporaries.emplace_back();
  temporaryt &t = temporaries[slot];
  t.act = act;
  t.cref = CREF_NONE;
  t.vars.clear();
  t.learnts.clear();
  t.live = true;
  temp_of_act[act] = slot;
  if(check)
  {
    bvt c = clause;
    c.push_back(literalt(act, true));
    check_temporaries.emplace_back(act, c);
  }

  std::vector<litt> lits;
  if(ok && simplify_clause(clause, lits))
  {
    for(auto p : lits)
      t.vars.push_back(var(p));
    lits.push_back(2 * act + 1);
    if(lits.size() == 1)
    {
      // the clause is false at level 0: the activation literal is
      // false, see release_temporary
      enqueue(lits[0], CREF_NONE);
    }
    else
    {
      // the literal !act first, so that it is watched
      std::swap(lits[0], lits.back());
      t.cref = alloc_clause(lits, false, 0);
      attach(t.cref);
    }
  }

  return literalt(act, false);
}

void ic3_domain_satt::release_temporary(literalt activation)
{
  backtrack(0);
  model_valid = false;
  unsigned act = activation.var_no();
  PRECONDITION(act < nvars && is_act[act]);
  temporaryt &t = temporaries[temp_of_act[act]];
  PRECONDITION(t.live && t.act == act);

  if(t.cref != CREF_NONE)
    delete_clause(t.cref);
  for(auto c : t.learnts)
    delete_clause(c);
  clean_watches();
  t.live = false;
  t.cref = CREF_NONE;
  t.learnts.clear();
  t.vars.clear();

  // No clause mentions the variable any more. A value at level 0 is
  // !act, which implies nothing, as no clause has the literal act.
  if(val[2 * act] != 0)
  {
    INVARIANT(level[act] == 0, "activation literal only fixed at level 0");
    auto it = std::find(trail.begin(), trail.end(), 2 * act + 1);
    INVARIANT(it != trail.end(), "fixed activation literal is false");
    trail.erase(it);
    qhead = trail.size();
    val[2 * act] = val[2 * act + 1] = 0;
    reason[act] = CREF_NONE;
  }
  if(check)
    check_temporaries.erase(
      std::remove_if(
        check_temporaries.begin(),
        check_temporaries.end(),
        [act](const std::pair<unsigned, bvt> &e) { return e.first == act; }),
      check_temporaries.end());
  INVARIANT(
    watches[2 * act].empty() && watches[2 * act + 1].empty(),
    "released activation literal is not watched");
  free_acts.push_back(act);
}

// ------------------------------------------------------------------
// domain

void ic3_domain_satt::perm_add(unsigned root)
{
  dfs_stack.push_back(root);
  while(!dfs_stack.empty())
  {
    unsigned v = dfs_stack.back();
    dfs_stack.pop_back();
    if(dom[v] == PERMANENT)
      continue;
    dom[v] = PERMANENT;
    if(gates->is_gate(v) && !full)
    {
      dfs_stack.push_back(gates->fanin_a[v]);
      dfs_stack.push_back(gates->fanin_b[v]);
    }
    else
    {
      perm_dec[v] = 1;
      if(val[2 * v] == 0)
        perm_heap.insert(v);
    }
  }
}

void ic3_domain_satt::build_domain(const bvt &assumption_lits)
{
  solve_id++;
  if(++dom_cur == PERMANENT)
  {
    for(auto &d : dom)
      if(d != PERMANENT)
        d = 0;
    dom_cur = 1;
  }
  query_heap.clear();
  query_leaves.clear();

  auto add_root = [this](unsigned root)
  {
    dfs_stack.push_back(root);
    while(!dfs_stack.empty())
    {
      unsigned v = dfs_stack.back();
      dfs_stack.pop_back();
      if(dom[v] >= dom_cur)
        continue;
      dom[v] = dom_cur;
      if(gates->is_gate(v))
      {
        dfs_stack.push_back(gates->fanin_a[v]);
        dfs_stack.push_back(gates->fanin_b[v]);
      }
      else
        query_leaves.push_back(v);
    }
  };

  for(const auto &t : temporaries)
    if(t.live)
    {
      add_root(t.act);
      for(auto v : t.vars)
        add_root(v);
    }

  for(auto l : assumption_lits)
    if(!l.is_constant() && gates->is_gate(l.var_no()))
      add_root(l.var_no());

  // A leaf assumption outside the domain is in no clause inside it, and
  // takes the assumed value. Unless that is in conflict with another
  // assumption or with its value at level 0: then the leaf joins the
  // domain, and the solver handles the conflict.
  for(auto l : assumption_lits)
  {
    if(l.is_constant())
      continue;
    unsigned v = l.var_no();
    if(in_domain(v))
      continue;
    char value = l.sign() ? 0 : 1;
    if(
      (free_stamp[v] == solve_id && free_value[v] != value) ||
      val[2 * v + (value ? 1 : 0)] == 1)
      add_root(v);
    else
    {
      free_stamp[v] = solve_id;
      free_value[v] = value;
    }
  }

  assumptions.clear();
  for(auto l : assumption_lits)
  {
    if(l.is_true())
      continue;
    if(in_domain(l.var_no()))
      assumptions.push_back(l.get());
    else
      stat_free++;
  }

  for(auto v : query_leaves)
    if(!perm_dec[v] && val[2 * v] == 0)
      query_heap.insert(v);

  stat_domain += query_leaves.size();
}

void ic3_domain_satt::insert_var_order(unsigned v)
{
  if(perm_dec[v])
    perm_heap.insert(v);
  else if(dom[v] == dom_cur && !gates->is_gate(v))
    query_heap.insert(v);
}

// ------------------------------------------------------------------
// search

void ic3_domain_satt::backtrack(int lvl)
{
  if(decision_level() <= lvl)
    return;
  for(std::size_t c = trail.size(); c-- > trail_lim[lvl];)
  {
    litt p = trail[c];
    unsigned v = var(p);
    val[p] = val[p ^ 1] = 0;
    reason[v] = CREF_NONE;
    phase[v] = (p & 1) ? 0 : 1;
    insert_var_order(v);
  }
  qhead = trail_lim[lvl];
  trail.resize(trail_lim[lvl]);
  trail_lim.resize(lvl);
}

ic3_domain_satt::creft ic3_domain_satt::propagate()
{
  creft confl = CREF_NONE;
  // above level 0, the clauses with a variable outside the domain are
  // ignored
  const bool all = full || decision_level() == 0;

  while(qhead < trail.size() && confl == CREF_NONE)
  {
    litt f = trail[qhead++] ^ 1; // the literal that became false
    stat_propagations++;
    auto &ws = watches[f];
    watchert *i = ws.data(), *j = ws.data(), *end = ws.data() + ws.size();

    while(i != end)
    {
      litt b = i->blocker;
      if(val[b] == 1 || (!all && !in_domain(var(b))))
      {
        *j++ = *i++;
        continue;
      }

      if(i->cref & BINARY_FLAG)
      {
        creft c = i->cref & ~BINARY_FLAG;
        *j++ = *i++;
        if(val[b] == -1)
        {
          confl = c;
          while(i != end)
            *j++ = *i++;
        }
        else
          enqueue(b, c);
        continue;
      }

      creft c = i->cref;
      litt *lits = clits(c);
      if(lits[0] == f)
      {
        lits[0] = lits[1];
        lits[1] = f;
      }
      litt first = lits[0];
      watchert w{c, first};
      if(first != b && val[first] == 1)
      {
        *j++ = w;
        i++;
        continue;
      }
      if(!all && !in_domain(var(first)))
      {
        *j++ = *i++;
        continue;
      }

      // look for a new literal to watch
      const uint32_t sz = csize(c);
      bool moved = false;
      for(uint32_t k = 2; k < sz; k++)
        if(val[lits[k]] != -1)
        {
          lits[1] = lits[k];
          lits[k] = f;
          watches[lits[1]].push_back(w);
          moved = true;
          break;
        }
      i++;
      if(moved)
        continue;

      // unit or conflicting
      *j++ = w;
      if(val[first] == -1)
      {
        confl = c;
        while(i != end)
          *j++ = *i++;
      }
      else
        enqueue(first, c);
    }
    ws.resize(j - ws.data());
  }

  if(confl != CREF_NONE)
    qhead = trail.size();
  return confl;
}

void ic3_domain_satt::bump_var(unsigned v)
{
  if((activity[v] += var_inc) > 1e100)
  {
    for(auto &a : activity)
      a *= 1e-100;
    var_inc *= 1e-100;
  }
  perm_heap.increase(v);
  query_heap.increase(v);
}

void ic3_domain_satt::bump_clause(creft c)
{
  if((cact(c) += cla_inc) > 1e20f)
  {
    for(auto l : learnts)
      cact(l) *= 1e-20f;
    cla_inc *= 1e-20f;
  }
}

bool ic3_domain_satt::lit_redundant(litt p, uint32_t abstract_levels)
{
  analyze_stack.clear();
  analyze_stack.push_back(p);
  const std::size_t top = analyze_toclear.size();
  while(!analyze_stack.empty())
  {
    unsigned qv = var(analyze_stack.back());
    analyze_stack.pop_back();
    creft c = reason[qv];
    litt *lits = clits(c);
    const uint32_t sz = csize(c);
    for(uint32_t k = 0; k < sz; k++)
    {
      litt l = lits[k];
      unsigned v = var(l);
      if(v == qv || seen[v] || level[v] == 0)
        continue;
      if(reason[v] != CREF_NONE && (abstract_level(v) & abstract_levels))
      {
        seen[v] = 1;
        analyze_stack.push_back(l);
        analyze_toclear.push_back(l);
      }
      else
      {
        for(std::size_t i = top; i < analyze_toclear.size(); i++)
          seen[var(analyze_toclear[i])] = 0;
        analyze_toclear.resize(top);
        return false;
      }
    }
  }
  return true;
}

void ic3_domain_satt::analyze(creft confl, int &backtrack_level, unsigned &lbd)
{
  int path = 0;
  bool have_p = false;
  unsigned pv = 0;
  learnt_clause.clear();
  learnt_clause.push_back(0);
  std::size_t index = trail.size();

  do
  {
    INVARIANT(confl != CREF_NONE, "implied literal has a reason");
    if(cflags(confl) & F_LEARNT)
      bump_clause(confl);
    litt *lits = clits(confl);
    const uint32_t sz = csize(confl);
    for(uint32_t k = 0; k < sz; k++)
    {
      litt q = lits[k];
      unsigned v = var(q);
      if(have_p && v == pv)
        continue;
      if(!seen[v] && level[v] > 0)
      {
        bump_var(v);
        seen[v] = 1;
        if(level[v] >= decision_level())
          path++;
        else
          learnt_clause.push_back(q);
      }
    }
    // the next literal of the current level on the trail
    while(!seen[var(trail[--index])])
      ;
    pv = var(trail[index]);
    have_p = true;
    confl = reason[pv];
    seen[pv] = 0;
    path--;
  } while(path > 0);
  learnt_clause[0] = trail[index] ^ 1;

  // recursive minimization
  analyze_toclear = learnt_clause;
  uint32_t abstract_levels = 0;
  for(std::size_t i = 1; i < learnt_clause.size(); i++)
    abstract_levels |= abstract_level(var(learnt_clause[i]));
  std::size_t j = 1;
  for(std::size_t i = 1; i < learnt_clause.size(); i++)
  {
    litt l = learnt_clause[i];
    if(reason[var(l)] == CREF_NONE || !lit_redundant(l, abstract_levels))
      learnt_clause[j++] = l;
  }
  learnt_clause.resize(j);
  for(auto l : analyze_toclear)
    seen[var(l)] = 0;

  // the second literal is one of the highest level
  if(learnt_clause.size() == 1)
    backtrack_level = 0;
  else
  {
    std::size_t max_i = 1;
    for(std::size_t i = 2; i < learnt_clause.size(); i++)
      if(level[var(learnt_clause[i])] > level[var(learnt_clause[max_i])])
        max_i = i;
    std::swap(learnt_clause[1], learnt_clause[max_i]);
    backtrack_level = level[var(learnt_clause[1])];
  }

  if(lbd_stamp.size() < trail_lim.size() + 2)
    lbd_stamp.resize(trail_lim.size() + 2, 0);
  lbd_cur++;
  lbd = 0;
  for(auto l : learnt_clause)
  {
    int lv = level[var(l)];
    if(lbd_stamp[lv] != lbd_cur)
    {
      lbd_stamp[lv] = lbd_cur;
      lbd++;
    }
  }
}

void ic3_domain_satt::analyze_final(litt p)
{
  // p is an assumption that is false
  failed_id++;
  failed_stamp[p] = failed_id;
  if(decision_level() == 0)
    return;
  seen[var(p)] = 1;
  for(std::size_t i = trail.size(); i-- > trail_lim[0];)
  {
    unsigned v = var(trail[i]);
    if(!seen[v])
      continue;
    if(reason[v] == CREF_NONE)
    {
      // a decision below the current one, hence an assumption, which
      // may be the negation of p
      failed_stamp[trail[i]] = failed_id;
    }
    else
    {
      creft c = reason[v];
      litt *lits = clits(c);
      const uint32_t sz = csize(c);
      for(uint32_t k = 0; k < sz; k++)
      {
        unsigned u = var(lits[k]);
        if(u != v && level[u] > 0)
          seen[u] = 1;
      }
    }
    seen[v] = 0;
  }
  seen[var(p)] = 0;
}

double ic3_domain_satt::luby(double y, int x)
{
  int size, seq;
  for(size = 1, seq = 0; size < x + 1; seq++, size = 2 * size + 1)
    ;
  while(size - 1 != x)
  {
    size = (size - 1) >> 1;
    seq--;
    x = x % size;
  }
  return std::pow(y, seq);
}

ic3_satt::resultt
ic3_domain_satt::solve(const bvt &assumption_lits, int conflict_budget)
{
  auto r = solve_inner(assumption_lits, conflict_budget);
  if(check && r == resultt::UNSAT)
    check_unsat(assumption_lits);
  return r;
}

ic3_satt::resultt
ic3_domain_satt::solve_inner(const bvt &assumption_lits, int conflict_budget)
{
  backtrack(0);
  model_valid = false;
  failed_id++;
  stat_solves++;
  clean_watches();

  if(!ok)
    return resultt::UNSAT;
  if(propagate() != CREF_NONE)
  {
    ok = false;
    return resultt::UNSAT;
  }

  for(auto l : assumption_lits)
    if(l.is_false())
    {
      failed_stamp[l.get()] = failed_id;
      return resultt::UNSAT;
    }

  // maintenance at level 0
  if(
    trail.size() > level0_at_simplify &&
    stat_propagations - props_at_simplify > num_permanent_lits)
    remove_satisfied();
  if(max_learnts == 0)
    max_learnts = std::max<std::size_t>(5000, num_permanent_lits / 6);
  if(learnts.size() >= max_learnts + trail.size())
    reduce_db();
  if(wasted * 2 > mem.size() && wasted > 4096)
    collect_garbage();

  build_domain(assumption_lits);

  uint64_t conflicts = 0;
  int restarts = 0;
  uint64_t restart_at = (uint64_t)(luby(2, restarts) * 100);

  while(true)
  {
    creft confl = propagate();
    if(confl != CREF_NONE)
    {
      conflicts++;
      stat_conflicts++;
      if(decision_level() == 0)
      {
        ok = false;
        return resultt::UNSAT;
      }
      int bt;
      unsigned lbd;
      analyze(confl, bt, lbd);
      backtrack(bt);
      if(learnt_clause.size() == 1)
        enqueue(learnt_clause[0], CREF_NONE);
      else
      {
        creft c = alloc_clause(learnt_clause, true, lbd);
        attach(c);
        learnts.push_back(c);
        for(auto l : learnt_clause)
          if((l & 1) && is_act[var(l)])
          {
            auto &t = temporaries[temp_of_act[var(l)]];
            if(t.live && t.act == var(l))
              t.learnts.push_back(c);
          }
        bump_clause(c);
        enqueue(learnt_clause[0], c);
      }
      decay();
      continue;
    }

    if(conflict_budget >= 0 && conflicts >= (uint64_t)conflict_budget)
    {
      backtrack(0);
      return resultt::UNKNOWN;
    }

    if(conflicts >= restart_at)
    {
      restarts++;
      restart_at = conflicts + (uint64_t)(luby(2, restarts) * 100);
      backtrack(0);
      if(learnts.size() >= max_learnts + trail.size())
        reduce_db();
      continue;
    }

    litt next = 0;
    bool have_next = false;
    while((std::size_t)decision_level() < assumptions.size())
    {
      litt p = assumptions[decision_level()];
      if(val[p] == 1)
        trail_lim.push_back(trail.size()); // dummy level
      else if(val[p] == -1)
      {
        analyze_final(p);
        backtrack(0);
        return resultt::UNSAT;
      }
      else
      {
        next = p;
        have_next = true;
        break;
      }
    }

    if(!have_next)
    {
      while(true)
      {
        while(!perm_heap.empty() && val[2 * perm_heap.top()] != 0)
          perm_heap.pop();
        while(!query_heap.empty() && val[2 * query_heap.top()] != 0)
          query_heap.pop();
        if(perm_heap.empty() && query_heap.empty())
          break;
        unsigned v;
        if(
          query_heap.empty() ||
          (!perm_heap.empty() &&
           activity[perm_heap.top()] >= activity[query_heap.top()]))
          v = perm_heap.pop();
        else
          v = query_heap.pop();
        next = phase[v] ? 2 * v : 2 * v + 1;
        have_next = true;
        stat_decisions++;
        break;
      }
      if(!have_next)
      {
        // every decision variable of the domain is assigned
        model_valid = true;
        if(check)
          check_model(assumption_lits);
        return resultt::SAT;
      }
    }

    trail_lim.push_back(trail.size());
    enqueue(next, CREF_NONE);
  }
}

// ------------------------------------------------------------------
// maintenance

void ic3_domain_satt::reduce_db()
{
  PRECONDITION(decision_level() == 0);
  // level-0 reasons are not used by the analysis
  for(auto p : trail)
    reason[var(p)] = CREF_NONE;

  std::vector<creft> candidates;
  std::vector<creft> keep;
  for(auto c : learnts)
  {
    if(cflags(c) & F_DELETED)
      continue;
    if(csize(c) > 2 && (cflags(c) >> 8) > 2)
      candidates.push_back(c);
    else
      keep.push_back(c);
  }
  std::sort(
    candidates.begin(),
    candidates.end(),
    [this](creft a, creft b) { return cact(a) < cact(b); });
  std::size_t half = candidates.size() / 2;
  for(std::size_t i = 0; i < candidates.size(); i++)
  {
    if(i < half)
      delete_clause(candidates[i]);
    else
      keep.push_back(candidates[i]);
  }
  learnts.swap(keep);
  max_learnts = max_learnts + max_learnts / 10;
  clean_watches();
}

void ic3_domain_satt::remove_satisfied()
{
  PRECONDITION(decision_level() == 0);
  for(auto p : trail)
    reason[var(p)] = CREF_NONE;
  for(creft c = 0; c < mem.size(); c += 3 + csize(c))
  {
    if(cflags(c) & F_DELETED)
      continue;
    litt *lits = clits(c);
    for(uint32_t k = 0; k < csize(c); k++)
      if(val[lits[k]] == 1)
      {
        if(!(cflags(c) & F_LEARNT))
          num_permanent_lits -=
            std::min<std::size_t>(num_permanent_lits, csize(c));
        delete_clause(c);
        break;
      }
  }
  clean_watches();
  level0_at_simplify = trail.size();
  props_at_simplify = stat_propagations;
}

void ic3_domain_satt::collect_garbage()
{
  PRECONDITION(decision_level() == 0);
  for(auto p : trail)
    reason[var(p)] = CREF_NONE;

  std::vector<uint32_t> to;
  to.reserve(mem.size() - wasted);
  // old cref -> new cref, stored in the activity word of the old clause
  for(creft c = 0; c < mem.size(); c += 3 + csize(c))
  {
    if(cflags(c) & F_DELETED)
      continue;
    creft n = (creft)to.size();
    to.insert(to.end(), mem.begin() + c, mem.begin() + c + 3 + csize(c));
    mem[c + 2] = n; // forwarding address
  }
  auto fwd = [this](creft c) { return (creft)mem[c + 2]; };

  auto remap_list = [&](std::vector<creft> &list)
  {
    std::size_t j = 0;
    for(auto c : list)
      if(!(cflags(c) & F_DELETED))
        list[j++] = fwd(c);
    list.resize(j);
  };
  remap_list(learnts);
  for(auto &t : temporaries)
  {
    if(t.cref != CREF_NONE)
      t.cref = (cflags(t.cref) & F_DELETED) ? CREF_NONE : fwd(t.cref);
    remap_list(t.learnts);
  }

  mem.swap(to);
  wasted = 0;

  for(auto &ws : watches)
    ws.clear();
  for(creft c = 0; c < mem.size(); c += 3 + csize(c))
    attach(c);
}

// ------------------------------------------------------------------
// self-check

void ic3_domain_satt::check_model(const bvt &assumption_lits)
{
  // Completion: assigned and free values; gates outside the domain by
  // evaluation in the order of the variable numbers, which is
  // topological; other leaves false.
  std::vector<int8_t> m(nvars, 0);
  for(unsigned v = 0; v < nvars; v++)
  {
    if(val[2 * v] != 0)
      m[v] = val[2 * v];
    else if(free_stamp[v] == solve_id)
      m[v] = free_value[v] ? 1 : -1;
  }
  auto lit_true = [&m](literalt l)
  {
    if(l.is_constant())
      return l.is_true();
    return (m[l.var_no()] == 1) != l.sign();
  };
  // the gate clauses, by output variable
  std::vector<std::vector<const bvt *>> gate_clauses(nvars);
  for(const auto &c : check_clauses)
  {
    unsigned o = 0;
    for(auto l : c)
      if(!l.is_constant())
        o = std::max(o, l.var_no());
    if(gates->is_gate(o))
      gate_clauses[o].push_back(&c);
  }
  for(unsigned v = 0; v < nvars; v++)
  {
    if(m[v] != 0)
      continue;
    if(gates->is_gate(v))
    {
      m[v] = -1;
      bool ok_false = true;
      for(auto c : gate_clauses[v])
      {
        bool sat = false;
        for(auto l : *c)
          sat = sat || lit_true(l);
        ok_false = ok_false && sat;
      }
      if(!ok_false)
        m[v] = 1;
    }
    else
      m[v] = -1;
  }
  auto check_clause = [&](const bvt &c, const char *what)
  {
    for(auto l : c)
      if(lit_true(l))
        return;
    std::ostringstream out;
    out << "ic3_domain_satt: completed model falsifies " << what << ":";
    for(auto l : c)
      out << ' ' << (l.sign() ? "-" : "") << l.var_no() << "("
          << (int)m[l.var_no()] << (in_domain(l.var_no()) ? ",dom" : "") << ")";
    INVARIANT(false, out.str());
  };
  for(const auto &c : check_clauses)
    check_clause(c, "a clause");
  for(const auto &t : check_temporaries)
    check_clause(t.second, "a temporary clause");
  for(auto l : assumption_lits)
    check_clause({l}, "an assumption");
}

void ic3_domain_satt::check_unsat(const bvt &assumption_lits)
{
  // the failed assumptions alone are unsatisfiable with all clauses
  auto S = new_ic3_minisat();
  S->set_no_variables(nvars);
  for(const auto &c : check_clauses)
    S->add_clause(c);
  for(const auto &t : check_temporaries)
    S->add_clause(t.second);
  bvt core;
  for(auto l : assumption_lits)
    if(!l.is_constant() && failed(l))
      core.push_back(l);
  for(auto l : assumption_lits)
    if(l.is_false())
      return;
  if(S->solve(core) == resultt::SAT)
  {
    std::ostringstream out;
    out << "ic3_domain_satt: wrong UNSAT, ok=" << ok << " core:";
    for(auto l : core)
      out << ' ' << (l.sign() ? "-" : "") << l.var_no();
    out << " assumptions:";
    for(auto l : assumption_lits)
      out << ' ' << (l.sign() ? "-" : "") << l.var_no();
    INVARIANT(false, out.str());
  }
}

// ------------------------------------------------------------------
// results

tvt ic3_domain_satt::model_value(literalt l) const
{
  PRECONDITION(model_valid);
  if(l.is_constant())
    return tvt(l.is_true());
  unsigned v = l.var_no();
  if(v < nvars && free_stamp[v] == solve_id)
    return tvt((free_value[v] != 0) != l.sign());
  switch(val[l.get()])
  {
  case 1:
    return tvt(true);
  case -1:
    return tvt(false);
  default:
    return tvt::unknown();
  }
}

bool ic3_domain_satt::failed(literalt assumption) const
{
  return failed_stamp[assumption.get()] == failed_id;
}

tvt ic3_domain_satt::fixed_value(unsigned v) const
{
  if(val[2 * v] == 0 || level[v] != 0)
    return tvt::unknown();
  return tvt(val[2 * v] == 1);
}

std::string ic3_domain_satt::statistics() const
{
  std::ostringstream out;
  out << "solves " << stat_solves << " decisions " << stat_decisions
      << " propagations " << stat_propagations << " conflicts "
      << stat_conflicts << " query-leaves " << stat_domain
      << " free-assumptions " << stat_free << " learnts " << learnts.size();
  return out.str();
}

std::unique_ptr<ic3_satt>
new_ic3_domain_sat(std::shared_ptr<const ic3_gatest> gates)
{
  return std::make_unique<ic3_domain_satt>(std::move(gates));
}
