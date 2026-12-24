import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.BoundText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Bound

open_if_ns ConLecheX86.Prove.F11.G2.Bound
open_if_ns ConLecheX86.Prove.F11.G2.Bound
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section ProofE

variable [XHost] (T : TierI)

/-- **`ib_check_bound` keeps the environment's image (THE RESULT).** The code the reader reads from the pinned
text of `ib_check_bound`, placed anywhere in any host program, meets `boundKC T FA nd` whenever the
code at `ib_flags_at` meets `flagsAtG T FA (144 + nd)` and the code at `ib_check_ctors` meets `ctorsC T nd` —
the SAME equality, which is where the obligation goes next. -/
theorem ib_check_bound_meetsKC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_bound k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA (144 + nd)).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hct : (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors")) :
    (boundKC T FA nd).Meets 0 (Kraken.Labels.label! "ib_check_bound") :=
  bound_meets_codeK T (code_eq_text ▸ hk) FA nd hfl hct

/-- **`ib_check_bound` keeps the environment's prefix**, from the equality. -/
theorem ib_check_bound_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_bound k)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA (144 + nd)).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hct : (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors")) :
    (boundEC T L FA nd).Meets 0 (Kraken.Labels.label! "ib_check_bound") :=
  bound_meetsE_of_KC T L FA nd (ib_check_bound_meetsKC T hk FA nd hfl hct)

end ProofE

end ConLecheX86.F2.Prove.F11.G2.Bound
