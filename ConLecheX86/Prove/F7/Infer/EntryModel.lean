import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3b.Infer

open Kraken.X64

open ConLecheX86.Model ConLeche

namespace ConLecheX86.Prove.F7.Infer.Entry

open ConLecheX86.Prove.F7

/-- **The slot in the text's order**: the probe; a hit is the answer; a miss runs the body and puts its answer. -/
def slotI (probe : Handle → RM (Option Handle)) (put : Handle → Handle → RM Unit) (body : Handle → RM Handle)
    (i : Handle) : RM Handle := do
  match ← probe i with
  | some r => pure r
  | none => do
    let r ← body i
    put i r
    pure r

/-- **The put as the text's callee makes it** (`kr_type_put`, `kr_x_put`): the model's put with the refresh
(`putUM`) when the tower keeps the slot, nothing at all otherwise (no refresh either). -/
def putKept (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) : RM Unit :=
  if sl.kept e then putUM fe e sl k v else pure ()

/-- A kept slot's put is `putUM`. -/
theorem putKept_of_kept {fe : EnvV} {e : Bool} {sl : Slot} (h : sl.kept e = true) :
    putKept fe e sl = putUM fe e sl := by
  funext k v
  simp only [putKept, h, ite_true]

/-! ## The runs of `slotI` -/

section Runs

variable {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit} {body : Handle → RM Handle}
  {i r : Handle} {σ σ₁ σ₂ σ₃ : RState}

theorem slotI_hit (hp : probe i σ = .ok (some r, σ₁)) : slotI probe put body i σ = .ok (r, σ₁) := by
  simp [slotI, hp, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

theorem slotI_miss (hp : probe i σ = .ok (none, σ₁)) (hb : body i σ₁ = .ok (r, σ₂))
    (hu : put i r σ₂ = .ok ((), σ₃)) : slotI probe put body i σ = .ok (r, σ₃) := by
  simp [slotI, hp, hb, hu, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

end Runs

theorem putKept_eager_infer (fe : EnvV) : putKept fe true .infer = putUM fe true .infer :=
  putKept_of_kept rfl

theorem putKept_eager_inferIO (fe : EnvV) : putKept fe true .inferIO = putUM fe true .inferIO :=
  putKept_of_kept rfl

theorem today_slotI (mkB : EnvV → Bodies)
    (hB : ∀ fe, (mkB fe).infer = inferB fe ∧ (mkB fe).inferIO = inferIOB fe) (fe : EnvV) (f : Nat) (e : Bool)
    (d : Nat) (i : Handle) :
    (theKnot mkB fe (f + 1) e).infer d i =
      slotI (probeU fe e .infer) (putKept fe e .infer) (fun i => inferBodyH (theKnot mkB fe f e) fe d i) i := by
  have h1 : (theKnot mkB fe (f + 1) e).infer d i =
      memoU fe e .infer (fun d i => (mkB fe).infer e (knotH fe (mkB fe) f e) d i) d i := rfl
  rw [h1, (hB fe).1]
  rfl

theorem today_slotIO (mkB : EnvV → Bodies)
    (hB : ∀ fe, (mkB fe).infer = inferB fe ∧ (mkB fe).inferIO = inferIOB fe) (fe : EnvV) (f : Nat) (e : Bool)
    (d : Nat) (i : Handle) :
    (theKnot mkB fe (f + 1) e).inferIO d i =
      slotI (probeU fe e .inferIO) (putKept fe e .inferIO)
        (fun i => inferBodyIOH (theKnot mkB fe f e) fe d i) i := by
  have h1 : (theKnot mkB fe (f + 1) e).inferIO d i =
      memoU fe e .inferIO (fun d i => (mkB fe).inferIO e (knotH fe (mkB fe) f e) d i) d i := rfl
  rw [h1, (hB fe).2]
  rfl

end ConLecheX86.Prove.F7.Infer.Entry
