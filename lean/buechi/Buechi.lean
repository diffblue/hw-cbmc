/-
Machine-checked proof of the Büchi product encoding used by EBMC.
-/

-- Specification: what is to be computed; no models of code
import Buechi.Spec.Definitions
import Buechi.Spec.SpotLanguage
import Buechi.Spec.Specification
-- Implementation: models of the C++
import Buechi.Impl.Encoding
import Buechi.Impl.Hoa
-- Proofs
import Buechi.Proof.Product
import Buechi.Proof.Specification
import Buechi.Proof.Encoding
import Buechi.Proof.Hoa
import Buechi.Proof.Sanity
