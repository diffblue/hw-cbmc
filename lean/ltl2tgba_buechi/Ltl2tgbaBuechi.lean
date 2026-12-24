/-
The bridge from the verified `ltl2tgba` (lean/ltl2tgba) to the Büchi
product encoding (lean/buechi).
-/

-- Specification: no models of code
import Ltl2tgbaBuechi.Spec.Atoms
-- Implementation: the command line and the HOA automaton ebmc reads
import Ltl2tgbaBuechi.Impl.Command
import Ltl2tgbaBuechi.Impl.ToHoa
-- Proofs
import Ltl2tgbaBuechi.Proof.ToHoa
import Ltl2tgbaBuechi.Proof.Command
import Ltl2tgbaBuechi.Proof.Bridge
import Ltl2tgbaBuechi.Proof.Sanity
