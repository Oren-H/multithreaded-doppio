import ConLecheX86.F2.Prove.F11.G2.AbsSortsK
import ConLecheX86.F2.Prove.F11.G2.AbsSortsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.AbsSorts

open_if_ns ConLecheX86.Prove.F11.G2.AbsSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section ProofK

variable [XHost] (T : TierI)

theorem ib_abs_ctor_sorts_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_abs_ctor_sorts k)
    (nd : Nat)
    (hlp : (allLPRG T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (absKC T nd).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts") :=
  ib_abs_ctor_sorts_meets_keep_code T (code_eq_text ▸ hk) nd hlp hop hfs

end ProofK

end ConLecheX86.F2.Prove.F11.G2.AbsSorts
