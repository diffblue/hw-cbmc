/-
A verified LTL-to-automata translator, a drop-in replacement for a subset
of Spot's `ltl2tgba`.
-/

-- Specification: no models of code
import Ltl2tgba.Spec.Basic
import Ltl2tgba.Spec.Sere
import Ltl2tgba.Spec.LTL
import Ltl2tgba.Spec.Omega
-- What Spot's ltl2tgba promises for its options
import Ltl2tgba.SpotContract.Options
-- Implementation
import Ltl2tgba.Impl.Sere
import Ltl2tgba.Impl.Nnf
import Ltl2tgba.Impl.Bdd
import Ltl2tgba.Impl.Tableau
import Ltl2tgba.Impl.Succs
import Ltl2tgba.Impl.SuccsG
import Ltl2tgba.Impl.BddFuel
import Ltl2tgba.Impl.Arena
import Ltl2tgba.Impl.SuccsFast
import Ltl2tgba.Impl.Explore
import Ltl2tgba.Impl.Post
import Ltl2tgba.Impl.Prune
import Ltl2tgba.Impl.Bisim
import Ltl2tgba.Impl.Sim
import Ltl2tgba.Impl.SimPrune
import Ltl2tgba.Impl.Acc
import Ltl2tgba.Impl.Cert
import Ltl2tgba.Impl.DelayCert
import Ltl2tgba.Impl.ValRed
import Ltl2tgba.Impl.RevSim
import Ltl2tgba.Impl.RevWeak
import Ltl2tgba.Impl.RevPrune
import Ltl2tgba.Impl.XPush
import Ltl2tgba.Impl.Simplify
import Ltl2tgba.Impl.Split
import Ltl2tgba.Impl.Empty
import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Impl.Merge
import Ltl2tgba.Impl.RamseyCert
import Ltl2tgba.Impl.RamseyFast
import Ltl2tgba.Impl.Redirect
import Ltl2tgba.Impl.Pipeline
-- Front end: scanner, parser, printers, command line (trusted, tested)
import Ltl2tgba.Front.Lexer
import Ltl2tgba.Front.Parser
import Ltl2tgba.Front.Print
import Ltl2tgba.Front.Cli
import Ltl2tgba.Front.Format
-- Proofs
import Ltl2tgba.Proof.Bdd
import Ltl2tgba.Proof.Sere
import Ltl2tgba.Proof.Nnf
import Ltl2tgba.Proof.Semantics
import Ltl2tgba.Proof.Tableau
import Ltl2tgba.Proof.Succs
import Ltl2tgba.Proof.Arena
import Ltl2tgba.Proof.SuccsG
import Ltl2tgba.Proof.SuccsFast
import Ltl2tgba.Proof.TableauSound
import Ltl2tgba.Proof.TableauComplete
import Ltl2tgba.Proof.Explore
import Ltl2tgba.Proof.Post
import Ltl2tgba.Proof.Degen
import Ltl2tgba.Proof.Complete
import Ltl2tgba.Proof.Prune
import Ltl2tgba.Proof.Bisim
import Ltl2tgba.Proof.Sim
import Ltl2tgba.Proof.SimPrune
import Ltl2tgba.Proof.Acc
import Ltl2tgba.Proof.Cert
import Ltl2tgba.Proof.DelayCert
import Ltl2tgba.Proof.ValRed
import Ltl2tgba.Proof.RevSim
import Ltl2tgba.Proof.RevWeak
import Ltl2tgba.Proof.RevPrune
import Ltl2tgba.Proof.XPush
import Ltl2tgba.Proof.Simplify
import Ltl2tgba.Proof.Shift
import Ltl2tgba.Proof.Split
import Ltl2tgba.Proof.Empty
import Ltl2tgba.Proof.Wdba
import Ltl2tgba.Proof.Merge
import Ltl2tgba.Proof.Ramsey
import Ltl2tgba.Proof.RamseyCert
import Ltl2tgba.Proof.Pipeline
