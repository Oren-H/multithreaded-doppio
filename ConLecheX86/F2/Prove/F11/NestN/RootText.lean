import ConLecheX86.F2.Prove.F11.NestN.Root
import ConLecheX86.F2.Prove.F11.NestN.RootCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN.Root

open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.F11.NestN (RtA)
open_if_ns ConLecheX86.F2.Prove.F11.NestN
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOutR ProgRO OutsCells NFrame FrameCells ncsSig NCsA)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open X86WP.Loop

section Proof

variable [XHost] (T : TierI)

/-- **`ib_nest_root` meets its contract (THE RESULT).** -/
theorem root_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_root k) (nd : Nat)
    (hnd : nd + 144 ≤ cStackSlack) {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} (hcs : (ConLecheX86.F2.Prove.F11.Nest.ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors")) :
    (rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root") :=
  root_meets_code T (ConLecheX86.F2.Prove.F11.NestN.RootCode.code_eq_text ▸ hk) nd hnd hcs

end Proof

end ConLecheX86.F2.Prove.F11.NestN.Root
