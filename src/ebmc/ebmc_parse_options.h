/*******************************************************************\

Module: Command Line Parsing

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef EBMC_PARSEOPTIONS_H
#define EBMC_PARSEOPTIONS_H

#include <util/parse_options.h>
#include <util/ui_message.h>

#include "ebmc_version.h"

class ebmc_parse_optionst:public parse_options_baset
{
public:
  virtual int doit();
  virtual void help();

  ebmc_parse_optionst(int argc, const char **argv)
    : parse_options_baset(
        "(diameter)(ediameter)"
        "(diatest)(statebits):(bound):(max-bound):"
        "(show-parse)(show-varmap)(show-symbol-table)(show-netlist)"
        "(show-ldg)(show-modules)(show-module-hierarchy)"
        "(show-rtl)"
        "(show-trans)(show-bdds)(show-formula)"
        "(show-traces)"
        "(modules-xml):"
        "(show-properties)(property):p:(trace)(waveform)(numbered-trace)"
        "(dimacs)(module):(top):"
        "(po)(cegar)(k-induction)(joint-induction)(2pi)(bound2):"
        "(outfile):(xml-ui)(verbosity):(gui)"
        "(json-modules):(json-properties):(json-result):"
        "(neural-liveness)(neural-engine):"
        "(reset):(ignore-initial)(initial-zero)"
        "(version)(verilog-rtl)(verilog-netlist)"
        "(compute-interpolant)(interpolation)(interpolation-vmcai)"
        "(ic3)(old-ic3)(property):(constr)(h)(new-mode)(aiger)"
        "(interpolation-word)(interpolator):(bdd)"
        "(bdd-direction):(bdd-no-reorder)(bdd-no-frontier)(bdd-no-restrict)"
        "(bdd-cluster-threshold):(bdd-no-and-exists)(bdd-no-order-conjuncts)"
        "(bdd-no-early-quantification)(bdd-reorder-threshold):"
        "(bdd-no-dfs-order)(bdd-no-coi)(bdd-no-reach-restrict)(bdd-fair-el)"
        "(bdd-no-fair-transitions)(bdd-no-early-exit)"
        "(ranking-function):"
        "(smt2)(bitwuzla)(boolector)(cvc5)(mathsat)(yices)(z3)"
        "(minisat)(cadical)"
        "(aig)(stop-induction)(stop-minimize)(start):(coverage)(naive)"
        "(simple-netlist)"
        "(compute-ct)(dot-netlist)(smv-netlist)(smv-word-level)"
        "(vcd):"
        "(random-traces)(trace-steps):(random-seed):(traces):"
        "(random-trace)(random-waveform)"
        "(bmc-with-assumptions)"
        "(coi)"
        "(liveness-to-safety)(buechi)"
        "f:"
        "I:(incdir):D:(define):"
        "I:(incdir):D:"
        "l:(libfile):"
        "y:(libdir):(libext):"
        "(preprocess)E(systemverilog)(vl2smv-extensions)"
        "(1800-2023)(1800-2017)(1800-2012)(1800-2009)(1800-2005)"
        "(1364-2005)(1364-2001)(1364-2001-noconfig)(1364-1995)"
        "(warn-implicit-nets)"
        "(lean-frontend)"
        "(tla-config):(tla-int-width):(tla-strict)",
        argc,
        argv,
        std::string("EBMC ") + EBMC_VERSION),
      ui_message_handler(cmdline, std::string("EBMC ") + EBMC_VERSION)
  {
  }

  virtual ~ebmc_parse_optionst() { }

protected:
  void register_languages();
  void plus_arg(const std::string &);

  void log_version_and_architecture(
    const std::string_view &front_end,
    const std::string_view &version);

  ui_message_handlert ui_message_handler;
};

#endif
