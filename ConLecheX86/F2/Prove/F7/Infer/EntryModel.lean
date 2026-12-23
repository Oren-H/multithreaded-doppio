import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.M3b.Infer
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.EntryModel

open Kraken.X64

open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
noncomputable section
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Entry

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-- **The put as the text's callee makes it** (`kr_type_put`, `kr_x_put`): the model's put with the refresh
(`putUM`) when the tower keeps the slot, nothing at all otherwise (no refresh either). -/
def putKept (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) : RM Unit :=
  if sl.kept e then putUMF2 L fe e sl k v else pure ()

/-- A kept slot's put is `putUM`. -/
theorem putKept_of_kept {L : Lim2} {fe : EnvV} {e : Bool} {sl : Slot} (h : sl.kept e = true) :
    putKept L fe e sl = putUMF2 L fe e sl := by
  funext k v
  simp only [putKept, h, ite_true]

/-! ## The runs of `slotI` -/

section Runs

variable {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit} {body : Handle → RM Handle}
  {i r : Handle} {σ σ₁ σ₂ σ₃ : RState}

end Runs

theorem putKept_eager_infer (L : Lim2) (fe : EnvV) : putKept L fe true .infer = putUMF2 L fe true .infer :=
  putKept_of_kept rfl

theorem putKept_eager_inferIO (L : Lim2) (fe : EnvV) : putKept L fe true .inferIO = putUMF2 L fe true .inferIO :=
  putKept_of_kept rfl

theorem today_slotI (L : Lim2) (mkB : EnvV → Bodies)
    (hB : ∀ fe, (mkB fe).infer = inferSWBF2 L fe ∧ (mkB fe).inferIO = inferIOBF2 fe) (fe : EnvV) (f : Nat) (e : Bool)
    (d : Nat) (i : Handle) :
    (theKnot L mkB fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeU fe e .infer) (putKept L fe e .infer) (fun i => inferBodyWHF2 L e (theKnot L mkB fe f e) fe d i) i := by
  have h1 : (theKnot L mkB fe (f + 1) e).infer d i =
      memoUF2 L fe e .infer (fun d i => (mkB fe).infer e (knotHF2 L fe (mkB fe) f e) d i) d i := rfl
  rw [h1, (hB fe).1]
  rfl

theorem today_slotIO (L : Lim2) (mkB : EnvV → Bodies)
    (hB : ∀ fe, (mkB fe).infer = inferSWBF2 L fe ∧ (mkB fe).inferIO = inferIOBF2 fe) (fe : EnvV) (f : Nat) (e : Bool)
    (d : Nat) (i : Handle) :
    (theKnot L mkB fe (f + 1) e).inferIO d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeU fe e .inferIO) (putKept L fe e .inferIO)
        (fun i => inferBodyIOHF2 (theKnot L mkB fe f e) fe d i) i := by
  have h1 : (theKnot L mkB fe (f + 1) e).inferIO d i =
      memoUF2 L fe e .inferIO (fun d i => (mkB fe).inferIO e (knotHF2 L fe (mkB fe) f e) d i) d i := rfl
  rw [h1, (hB fe).2]
  rfl

end
end ConLecheX86.F2.Prove.F7.Infer.Entry
