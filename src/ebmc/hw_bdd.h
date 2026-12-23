/*******************************************************************\

Module: A BDD package for the BDD engine

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// A reduced, ordered BDD package with complement edges, a hashed
/// unique table per variable, a global computed table, reference
/// counting with deferred garbage collection, fused relational product
/// (and-exists), multi-variable quantification, variable renaming and
/// dynamic variable reordering by group sifting.

#ifndef CPROVER_EBMC_HW_BDD_H
#define CPROVER_EBMC_HW_BDD_H

#include <cstdint>
#include <iosfwd>
#include <limits>
#include <map>
#include <string>
#include <vector>

class hw_bdd_mgrt;

/// A reference to a BDD node. An edge is (node index << 1) | complement.
/// Node 0 is the terminal; edge 0 is true and edge 1 is false.
class hw_bddt
{
public:
  hw_bddt() : mgr(nullptr), e(0)
  {
  }

  hw_bddt(const hw_bddt &other);
  hw_bddt(hw_bddt &&other) noexcept : mgr(other.mgr), e(other.e)
  {
    other.mgr = nullptr;
  }
  ~hw_bddt();

  hw_bddt &operator=(const hw_bddt &other);
  hw_bddt &operator=(hw_bddt &&other) noexcept;

  hw_bddt operator!() const;
  hw_bddt operator&(const hw_bddt &) const;
  hw_bddt operator|(const hw_bddt &) const;
  hw_bddt operator^(const hw_bddt &) const;
  /// equivalence, as a BDD
  hw_bddt operator==(const hw_bddt &) const;

  bool is_initialized() const
  {
    return mgr != nullptr;
  }

  bool is_true() const
  {
    return e == 0;
  }

  bool is_false() const
  {
    return e == 1;
  }

  bool is_constant() const
  {
    return (e >> 1) == 0;
  }

  /// the variable index of the top node
  unsigned var() const;

  /// the cofactors with respect to the top variable
  hw_bddt low() const;
  hw_bddt high() const;

  /// a number that identifies the function, for hashing and visited sets
  unsigned node_number() const
  {
    return e;
  }

  /// number of nodes in the DAG of this BDD
  std::size_t size() const;

  void clear();

  // internal
  hw_bddt(hw_bdd_mgrt *_mgr, std::uint32_t _e);
  hw_bdd_mgrt *mgr;
  std::uint32_t e;
};

class hw_bdd_mgrt
{
public:
  hw_bdd_mgrt();
  ~hw_bdd_mgrt();

  hw_bdd_mgrt(const hw_bdd_mgrt &) = delete;
  hw_bdd_mgrt &operator=(const hw_bdd_mgrt &) = delete;

  /// Create a new variable, placed below all existing ones.
  hw_bddt Var(const std::string &label);

  hw_bddt True()
  {
    return hw_bddt(this, 0);
  }

  hw_bddt False()
  {
    return hw_bddt(this, 1);
  }

  /// the BDD for the variable with the given index
  hw_bddt var_bdd(unsigned var);

  std::size_t number_of_vars() const
  {
    return labels.size();
  }

  const std::string &label(unsigned var) const
  {
    return labels[var];
  }

  /// nodes in use (live or not yet collected)
  std::size_t number_of_nodes() const
  {
    return nodes.size() - free_count - 1;
  }

  std::size_t peak_nodes() const
  {
    return peak;
  }

  // Operations
  hw_bddt ite(const hw_bddt &f, const hw_bddt &g, const hw_bddt &h);

  /// A cube is the conjunction of the variables to quantify.
  hw_bddt cube(const std::vector<unsigned> &vars);
  hw_bddt exists(const hw_bddt &f, const hw_bddt &cube);
  hw_bddt forall(const hw_bddt &f, const hw_bddt &cube);
  /// exists cube . f & g, without building f & g
  hw_bddt and_exists(const hw_bddt &f, const hw_bddt &g, const hw_bddt &cube);

  /// Rename variables. The map assigns to each variable index the index
  /// it is replaced by. Any map is allowed: renaming falls back to ite
  /// when the order of the variables is not preserved.
  /// Returns an identifier for repeated use of the same map.
  unsigned register_rename(const std::vector<unsigned> &map);
  hw_bddt rename(const hw_bddt &f, unsigned map_id);

  /// generalised cofactor (Coudert/Madre restrict) of f by care set c;
  /// agrees with f wherever c holds
  hw_bddt restrict_care(const hw_bddt &f, const hw_bddt &c);

  /// the variables a BDD depends on
  std::vector<unsigned> support(const hw_bddt &f);

  /// a satisfying assignment, as a map from variable to value
  bool one_sat(const hw_bddt &f, std::map<unsigned, bool> &assignment);

  std::string cubes(const hw_bddt &f);

  // Variable ordering

  /// the position of a variable in the order (0 = top)
  unsigned level(unsigned var) const
  {
    return var_level[var];
  }

  /// Variables in the same group are kept adjacent, in their relative
  /// order, by reordering. The group consists of the variables with
  /// indices first ... first+size-1, which must be adjacent levels.
  void make_group(unsigned first, unsigned size);

  /// enable dynamic reordering, triggered when the node count grows
  void enable_reordering(bool enable, std::size_t first_threshold = 20000);

  /// reorder now, by group sifting
  void reorder();

  std::size_t number_of_reorderings() const
  {
    return reorderings;
  }

  std::size_t number_of_gcs() const
  {
    return gcs;
  }

  /// Thrown by an operation when the number of steps exceeds the limit.
  /// The operation is abandoned; its partial results are garbage, and the
  /// computed table only holds complete results, so the manager stays
  /// consistent.
  struct budget_exceededt
  {
  };

  /// abandon operations once number_of_steps() exceeds this
  void set_step_limit(std::size_t limit)
  {
    step_limit = limit;
  }

  std::size_t get_step_limit() const
  {
    return step_limit;
  }

  /// whether the work of reordering counts towards the steps
  void set_count_reorder_steps(bool value)
  {
    count_reorder_steps = value;
  }

  /// The number of recursive steps of the operations so far, a
  /// deterministic measure of the work done.
  std::size_t number_of_steps() const
  {
    return steps;
  }

  /// seconds spent reordering
  double reorder_time() const
  {
    return reorder_seconds;
  }

  void gc();

  // reference counting, used by hw_bddt
  void ref(std::uint32_t e)
  {
    if(e > 1)
      nodes[e >> 1].ref++;
  }

  void deref(std::uint32_t e)
  {
    if(e > 1)
      nodes[e >> 1].ref--;
  }

  /// To be called before each top-level operation: may run garbage
  /// collection or reordering. Not to be called during an operation.
  void maintenance();

  struct nodet
  {
    std::uint32_t var;
    std::uint32_t low, high; // edges; high is never complemented
    std::uint32_t next;      // next node in the hash chain
    std::uint32_t ref;
  };

  std::vector<nodet> nodes;

  std::uint32_t top_level(std::uint32_t e) const
  {
    return (e >> 1) == 0 ? terminal_level : var_level[nodes[e >> 1].var];
  }

  // internal recursive operations, on edges
  std::uint32_t mk(std::uint32_t var, std::uint32_t low, std::uint32_t high);
  std::uint32_t and_rec(std::uint32_t f, std::uint32_t g);
  std::uint32_t xor_rec(std::uint32_t f, std::uint32_t g);
  std::uint32_t ite_rec(std::uint32_t f, std::uint32_t g, std::uint32_t h);
  std::uint32_t exists_rec(std::uint32_t f, std::uint32_t cube);
  std::uint32_t
  and_exists_rec(std::uint32_t f, std::uint32_t g, std::uint32_t cube);
  std::uint32_t rename_rec(std::uint32_t f, unsigned map_id);
  std::uint32_t restrict_rec(std::uint32_t f, std::uint32_t c);

  static constexpr std::uint32_t terminal_level = 0xffffffffu;
  static constexpr std::uint32_t nil = 0xffffffffu;

protected:
  std::vector<std::string> labels;
  std::vector<std::uint32_t> var_level; // var -> level
  std::vector<std::uint32_t> level_var; // level -> var

  // group of each variable: index of the first variable of the group
  std::vector<std::uint32_t> group_first;
  std::vector<std::uint32_t> group_size;

  // unique table: one hash table per variable
  struct subtablet
  {
    std::vector<std::uint32_t> buckets; // heads of chains
    std::size_t count = 0;
  };

  std::vector<subtablet> subtables;

  std::uint32_t free_list = nil;
  std::size_t free_count = 0;
  std::size_t peak = 0;

  // computed table
  struct cache_entryt
  {
    std::uint32_t op, f, g, h, result;
  };

  std::vector<cache_entryt> cache;
  mutable std::size_t steps = 0;
  std::size_t step_limit = std::numeric_limits<std::size_t>::max();
  bool count_reorder_steps = false;
  std::size_t cache_mask = 0;

  enum opt : std::uint32_t
  {
    OP_NONE = 0,
    OP_AND,
    OP_XOR,
    OP_ITE,
    OP_EXISTS,
    OP_AND_EXISTS,
    OP_RESTRICT,
    OP_RENAME_BASE // + map id
  };

  bool cache_lookup(
    std::uint32_t op,
    std::uint32_t f,
    std::uint32_t g,
    std::uint32_t h,
    std::uint32_t &result) const
  {
    if(++steps > step_limit)
      throw budget_exceededt();
    const cache_entryt &c = cache[hash3(op, f, g, h) & cache_mask];
    if(c.op == op && c.f == f && c.g == g && c.h == h)
    {
      result = c.result;
      return true;
    }
    return false;
  }

  void cache_insert(
    std::uint32_t op,
    std::uint32_t f,
    std::uint32_t g,
    std::uint32_t h,
    std::uint32_t result)
  {
    cache_entryt &c = cache[hash3(op, f, g, h) & cache_mask];
    c.op = op;
    c.f = f;
    c.g = g;
    c.h = h;
    c.result = result;
  }

  static std::size_t
  hash3(std::uint32_t op, std::uint32_t f, std::uint32_t g, std::uint32_t h)
  {
    std::uint64_t x = (std::uint64_t(f) << 32) ^ g;
    x ^= (std::uint64_t(h) << 21) ^ (std::uint64_t(op) << 50);
    x *= 0x9e3779b97f4a7c15ull;
    x ^= x >> 29;
    x *= 0xbf58476d1ce4e5b9ull;
    x ^= x >> 32;
    return std::size_t(x);
  }

  static std::size_t
  hash_node(std::uint32_t low, std::uint32_t high, std::size_t mask)
  {
    std::uint64_t x = (std::uint64_t(low) << 32) | high;
    x *= 0x9e3779b97f4a7c15ull;
    x ^= x >> 31;
    return std::size_t(x) & mask;
  }

  void clear_cache();
  void resize_cache(std::size_t entries);
  void subtable_insert(std::uint32_t var, std::uint32_t index);
  void subtable_remove(std::uint32_t var, std::uint32_t index);
  void subtable_grow(std::uint32_t var);
  std::uint32_t new_node();
  void free_node(std::uint32_t index);

  std::vector<std::vector<std::uint32_t>> rename_maps;

  // garbage collection and reordering
  std::size_t gc_threshold = 1u << 16;
  bool reordering_enabled = false;
  std::size_t reorder_threshold = 0;
  std::size_t reorderings = 0;
  std::size_t gcs = 0;
  double reorder_seconds = 0;
  std::size_t live_nodes(); // after gc

  // reordering by group sifting
  void swap_levels(std::uint32_t level); // swaps level and level+1
  void swap_groups(std::uint32_t level); // the group at level with next
  void sift_group(std::uint32_t first_var);
  std::size_t sift_max_growth_numerator = 12; // 1.2
  void deref_rec(std::uint32_t e);

  friend class hw_bddt;
};

// inline members of hw_bddt

inline hw_bddt::hw_bddt(hw_bdd_mgrt *_mgr, std::uint32_t _e) : mgr(_mgr), e(_e)
{
  mgr->ref(e);
}

inline hw_bddt::hw_bddt(const hw_bddt &other) : mgr(other.mgr), e(other.e)
{
  if(mgr != nullptr)
    mgr->ref(e);
}

inline hw_bddt::~hw_bddt()
{
  if(mgr != nullptr)
    mgr->deref(e);
}

inline void hw_bddt::clear()
{
  if(mgr != nullptr)
    mgr->deref(e);
  mgr = nullptr;
  e = 0;
}

inline hw_bddt &hw_bddt::operator=(const hw_bddt &other)
{
  if(other.mgr != nullptr)
    other.mgr->ref(other.e);
  if(mgr != nullptr)
    mgr->deref(e);
  mgr = other.mgr;
  e = other.e;
  return *this;
}

inline hw_bddt &hw_bddt::operator=(hw_bddt &&other) noexcept
{
  if(this != &other)
  {
    if(mgr != nullptr)
      mgr->deref(e);
    mgr = other.mgr;
    e = other.e;
    other.mgr = nullptr;
  }
  return *this;
}

inline hw_bddt hw_bddt::operator!() const
{
  return hw_bddt(mgr, e ^ 1);
}

inline unsigned hw_bddt::var() const
{
  return mgr->nodes[e >> 1].var;
}

inline hw_bddt hw_bddt::low() const
{
  return hw_bddt(mgr, mgr->nodes[e >> 1].low ^ (e & 1));
}

inline hw_bddt hw_bddt::high() const
{
  return hw_bddt(mgr, mgr->nodes[e >> 1].high ^ (e & 1));
}

// free functions with the miniBDD interface
hw_bddt exists(const hw_bddt &u, unsigned var);
std::string cubes(const hw_bddt &u);

#endif // CPROVER_EBMC_HW_BDD_H
