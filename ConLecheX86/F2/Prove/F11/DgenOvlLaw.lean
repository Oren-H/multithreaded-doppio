import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.Ovl
open_if_ns ConLecheX86.Prove.F11.Dgen.Ovl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.Ovl

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- **The tier's knot cells hold `S_OVL_N`** (`S + 536`): at every image that stands for a model state at the view
`fe`, the length of the view's overlay, a 64-bit count, in a cell carved out of `KCells`. -/
def OvlCellT (T : TierI) : Prop :=
  ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → fe.ovl.length < 2 ^ 64 ∧
    ∀ S B : BitVec 64, ∃ Q, KCells T.V S B x = ((S + 536#64) ↦₆₄ BitVec.ofNat 64 fe.ovl.length) ∗ Q

variable (T : TierI)

omit [XHost] in
/-- `LawsEd.ovl_cell`'s form, from the law. -/
theorem ovl_cell_of (hT : OvlCellT T) {α : Type} (a : IArgs T α) :
    ∀ (x : KImg T.V) (σ : RState), KRep T.V a.fe x σ →
      ∃ Q, KCells T.V a.S a.B x = ((a.S + 536#64) ↦₆₄ BitVec.ofNat 64 a.fe.ovl.length) ∗ Q :=
  fun x σ hrep => (hT a.fe x σ hrep).2 a.S a.B

/-- `LawsEd.ovl_acc`'s form, at every tier: `S_OVL_N` lies in the state block. -/
theorem ovl_acc_of {α : Type} (a : IArgs T α) :
    ∀ x : KImg T.V, KAcc T.V a.S a.B x → RdOK (a.S + 536#64) 8 :=
  fun _ h => RdOK.of_wr (h.1.1.sub 536 8 (by decide))

omit [XHost] in
/-- `LawsEd.ovl_len`'s form, from the law at the entry's image. -/
theorem ovl_len_of (hT : OvlCellT T) {α : Type} {a : IArgs T α} (hrep : KRep T.V a.fe a.x a.σ) :
    a.fe.ovl.length < 2 ^ 64 :=
  (hT a.fe a.x a.σ hrep).1

end ConLecheX86.F2.Prove.F11.Dgen.Ovl
