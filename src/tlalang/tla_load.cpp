/*******************************************************************\

Module: TLA+ Module Loading

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Module Loading

#include "tla_load.h"

#include <util/unicode.h>

#include <ebmc/ebmc_error.h>

#include "tla_parser.h"

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <functional>
#include <map>
#include <set>
#include <sstream>

std::string tla_read_file(const std::string &file_name)
{
  std::ifstream in{widen_if_needed(file_name), std::ios::binary};

  if(!in)
    throw ebmc_errort{}.with_exit_code(1) << "failed to open " << file_name;

  std::ostringstream buffer;
  buffer << in.rdbuf();
  return buffer.str();
}

/// modules that are implemented natively, or that are rejected later
static bool is_builtin_module(const std::string &name)
{
  static const std::set<std::string> builtin = {
    "Naturals", "Integers", "FiniteSets", "TLC", "TLAPS", "Sequences"};
  return builtin.count(name) != 0;
}

/// The modules that a module EXTENDS or INSTANCEs, in this order.
static std::vector<std::string> imports(const tla_modulet &module)
{
  std::vector<std::string> result = module.extends;
  for(const auto &inst : module.instances)
    result.push_back(inst.module);
  for(const auto &inst : module.named_instances)
    result.push_back(inst.instance_module);
  return result;
}

/// SANY rejects circular EXTENDS and INSTANCE dependencies.  Reports the
/// first cycle found by a depth-first search from the modules in load
/// order.
static void check_cycles(const std::vector<tla_modulet> &modules)
{
  std::map<std::string, const tla_modulet *> by_name;
  for(const auto &m : modules)
    by_name.emplace(m.name, &m);

  enum class colort
  {
    WHITE,
    GREY,
    BLACK
  };
  std::map<std::string, colort> color;
  std::vector<std::string> stack;

  std::function<void(const std::string &)> visit = [&](const std::string &name)
  {
    color[name] = colort::GREY;
    stack.push_back(name);
    for(const auto &i : imports(*by_name.at(name)))
    {
      if(!by_name.count(i))
        continue; // a built-in or library module
      if(color[i] == colort::GREY)
      {
        std::string cycle;
        auto it = std::find(stack.begin(), stack.end(), i);
        for(; it != stack.end(); it++)
          cycle += *it + " -> ";
        throw ebmc_errort{}.with_exit_code(1)
          << "circular dependency of modules: " << cycle << i;
      }
      if(color[i] == colort::WHITE)
        visit(i);
    }
    stack.pop_back();
    color[name] = colort::BLACK;
  };

  for(const auto &m : modules)
    if(color[m.name] == colort::WHITE)
      visit(m.name);
}

std::vector<tla_modulet> tla_load_modules(const std::string &root_file)
{
  std::vector<tla_modulet> modules;
  modules.push_back(tla_parse(tla_read_file(root_file), root_file));

  const auto directory = std::filesystem::path(root_file).parent_path();
  std::set<std::string> loaded{modules.front().name};

  for(std::size_t i = 0; i < modules.size(); i++)
  {
    for(const auto &name : imports(modules[i]))
    {
      if(is_builtin_module(name) || loaded.count(name))
        continue;
      auto path = directory / (name + ".tla");
      if(!std::filesystem::exists(path))
      {
        // rejected later if it is a known library module
        loaded.insert(name);
        static const std::set<std::string> library = {
          "Bags",
          "Reals",
          "Json",
          "Randomization",
          "TLCExt",
          "RealTime",
          "Toolbox",
          "SequencesExt",
          "Functions",
          "FiniteSetsExt",
          "Folds",
          "Graphs",
          "Bitwise",
          "IOUtils",
          "CSV",
          "VectorClocks",
          "Combinatorics",
          "Relation",
          "Statistics",
          "BagsExt",
          "DyadicRationals",
          "UndirectedGraphs",
          "HTML",
          "SVG",
          "ShiViz",
          "GraphViz",
          "DifferentialEquations",
          "CBOR"};
        if(library.count(name))
          continue;
        throw ebmc_errort{}.with_exit_code(1)
          << "module " << name << " not found (looked for " << path.string()
          << ")";
      }
      loaded.insert(name);
      modules.push_back(tla_parse(tla_read_file(path.string()), path.string()));
      if(modules.back().name != name)
        throw ebmc_errort{}.with_exit_code(1)
          << path.string() << " contains module " << modules.back().name
          << ", expected " << name;
    }
  }

  check_cycles(modules);

  return modules;
}
