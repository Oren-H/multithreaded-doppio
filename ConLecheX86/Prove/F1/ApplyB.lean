import ConLecheX86.Prove.F1.ApplyLN

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Apply

variable [XHost]
variable {V : Tables} {R : Type}

/-- **The contract of an applier with a caller buffer.** -/
def applyBC (V : Tables) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids'⌝ ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bacc x.r t

/-- The equation lemma of `applyBC`, made once here (see `applyC`'s). -/
example : True := by have := @applyBC.eq_1; trivial

/-! ## Lean-level facts for the two-maker appliers -/

omit [XHost] in
/-- A handle that decodes as a string is live. -/
theorem live_of_decodeS {st : Store} {h : Handle} (hd : (st.decodeS h).isSome) :
    ∃ v, st.node? h = some (.s v) := by
  have hne : st.viewS? h ≠ none := by
    intro h0
    rw [Store.decodeS, h0] at hd
    simp at hd
  unfold Store.viewS? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

end ConLecheX86.Prove.F1.Apply
