/*******************************************************************\

Module: TLA+ Language Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Language Interface

#include "tla_ebmc_language.h"

#include <util/cmdline.h>
#include <util/string2int.h>
#include <util/unicode.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>

#include "tla_config.h"
#include "tla_lowering.h"
#include "tla_parser.h"

#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>

static std::string read_file(const std::string &file_name)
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

/// Loads the root module and the modules it EXTENDS or INSTANCEs from
/// the directory of the root module.  The root module comes first.
static std::vector<tla_modulet> load_modules(const std::string &root_file)
{
  std::vector<tla_modulet> modules;
  modules.push_back(tla_parse(read_file(root_file), root_file));

  const auto directory = std::filesystem::path(root_file).parent_path();
  std::set<std::string> loaded{modules.front().name};

  for(std::size_t i = 0; i < modules.size(); i++)
  {
    std::vector<std::string> imports = modules[i].extends;
    for(const auto &inst : modules[i].instances)
      imports.push_back(inst.module);

    for(const auto &name : imports)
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
      modules.push_back(tla_parse(read_file(path.string()), path.string()));
      if(modules.back().name != name)
        throw ebmc_errort{}.with_exit_code(1)
          << path.string() << " contains module " << modules.back().name
          << ", expected " << name;
    }
  }

  return modules;
}

std::optional<transition_systemt> tla_ebmc_languaget::transition_system()
{
  if(cmdline.args.size() != 1)
    throw ebmc_errort{}.with_exit_code(1) << "TLA+ uses a single root module";

  const std::string &file_name = cmdline.args.front();

  if(cmdline.isset("show-parse"))
  {
    auto module = tla_parse(read_file(file_name), file_name);
    module.output(std::cout);
    return {};
  }

  auto modules = load_modules(file_name);

  std::string config_file;
  if(cmdline.isset("tla-config"))
    config_file = cmdline.get_value("tla-config");
  else
  {
    config_file = file_name;
    if(
      config_file.size() >= 4 &&
      config_file.substr(config_file.size() - 4) == ".tla")
      config_file.resize(config_file.size() - 4);
    config_file += ".cfg";
  }

  if(!std::filesystem::exists(config_file))
    throw ebmc_errort{}.with_exit_code(1)
      << "TLC configuration " << config_file << " not found (use --tla-config)";

  auto config = tla_parse_config(read_file(config_file), config_file);

  tla_lowering_optionst options;

  if(cmdline.isset("tla-int-width"))
  {
    auto w = unsafe_string2unsigned(cmdline.get_value("tla-int-width"));
    if(w < 2 || w > 62)
      throw ebmc_errort{}.with_exit_code(1)
        << "--tla-int-width must be between 2 and 62";
    options.int_width = w;
  }

  auto result = tla_lowering(modules, config, options, message_handler);

  if(cmdline.isset("show-symbol-table"))
  {
    std::cout << result.symbol_table;
    return {};
  }

  return result;
}
