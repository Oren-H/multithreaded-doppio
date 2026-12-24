import ConLecheX86.F2.Prove.Head.WmHeadArg

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

/-! ## Whether there is a piece -/

section Piece

variable {fe : EnvV} {num : Handle → Nat} {st : Store} {E h : Handle} {as : List Handle} {m : Nat}

variable {nm us : Handle} (hv : st.viewE? h = some (.const nm us))
include hv

end Piece

/-! ## The step -/

section Step

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat} {n : Nat} {y : KArgs (KView.withEnv W) HA} {Q E c v C w : Handle} {ts vs as bs : List Handle}
  {j : Nat} {σ σ₁ σ₂ σ₃ : RState}

/-- One step of the loop. -/
theorem loop_succ (fe : EnvV) (num : Handle → Nat) (k : KnotH) (D j : Nat) (E : Handle) : headLoopHF2 fe num k D (j + 1) E = (do
    if (← lbrM E) ≠ 0 then pure none
    else
    match headPiece fe num (← get).store E with
    | none => pure (some E)
    | some (c, as, bs) => do
      let v ← constValHF2 fe c
      if (← lbrM v) ≠ 0 then pure (some E)
      else do
        let C ← Red.mkAppRangeF2 v as.toArray 0 as.length
        let W ← k.whnfCore false D C
        if (← lbrM W) ≠ 0 then pure (some E)
        else do
          let E' ← headTakeHF2 W bs
          headLoopHF2 fe num k D j E') := by rfl

theorem lbrM_bind {α : Type} {v : Handle} {f : Nat → RM α} {σ : RState} : (lbrM v >>= f) σ = f (σ.store.lbr v) σ := by rfl

/-- The loop at a piece whose constant's value is known. -/
theorem loop_value (h0 : σ.store.lbr E = 0) (hp : headPiece y.fe (num y.fe) σ.store E = some (c, as, bs)) (h1 : constValHF2 y.fe c σ = .ok (v, σ₁)) :
    headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) (j + 1) E σ =
      (if σ₁.store.lbr v ≠ 0 then (pure (some E) : RM (Option Handle)) else do
        let C ← Red.mkAppRangeF2 v as.toArray 0 as.length
        let W ← (K y.fe n y.e).whnfCore false (y.a.d + vs.length) C
        if (← lbrM W) ≠ 0 then pure (some E)
        else do
          let E' ← headTakeHF2 W bs
          headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) j E') σ₁ := by
  rw [loop_succ, lbrM_bind, ite_eq_right (fun hne => hne h0), get_bind, hp]
  dsimp only
  rw [rm_bind h1, lbrM_bind]

/-- **The value has a loose variable**: `E` is the last term. -/
theorem steps_value_open (h0 : σ.store.lbr E = 0) (hp : headPiece y.fe (num y.fe) σ.store E = some (c, as, bs)) (h1 : constValHF2 y.fe c σ = .ok (v, σ₁)) (hv : σ₁.store.lbr v ≠ 0) :
    stepsM K num n y Q ts vs (j + 1) E σ = headEndHF2 y.a.d Q ts vs (some E) σ₁ := by
  have h := loop_value (K := K) (vs := vs) (n := n) (j := j) h0 hp h1
  rw [ite_eq_left hv] at h
  unfold stepsM
  exact rm_bind h

/-- **The answer has one**: so is it. -/
theorem steps_answer_open (h0 : σ.store.lbr E = 0) (hp : headPiece y.fe (num y.fe) σ.store E = some (c, as, bs)) (h1 : constValHF2 y.fe c σ = .ok (v, σ₁)) (hv : σ₁.store.lbr v = 0)
    (h2 : Red.mkAppRangeF2 v as.toArray 0 as.length σ₁ = .ok (C, σ₂)) (h3 : (K y.fe n y.e).whnfCore false (y.a.d + vs.length) C σ₂ = .ok (w, σ₃)) (hw : σ₃.store.lbr w ≠ 0) :
    stepsM K num n y Q ts vs (j + 1) E σ = headEndHF2 y.a.d Q ts vs (some E) σ₃ := by
  have h := loop_value (K := K) (vs := vs) (n := n) (j := j) h0 hp h1
  rw [ite_eq_right (fun hne => hne hv), rm_bind h2, rm_bind h3] at h
  have h' : headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) (j + 1) E σ = .ok (some E, σ₃) := by
    rw [h, lbrM_bind, ite_eq_left hw]; rfl
  unfold stepsM
  exact rm_bind h'

/-- **The answer is taken**: the arguments behind the piece go to it, and the steps go on. -/
theorem steps_answer (h0 : σ.store.lbr E = 0) (hp : headPiece y.fe (num y.fe) σ.store E = some (c, as, bs)) (h1 : constValHF2 y.fe c σ = .ok (v, σ₁)) (hv : σ₁.store.lbr v = 0)
    (h2 : Red.mkAppRangeF2 v as.toArray 0 as.length σ₁ = .ok (C, σ₂)) (h3 : (K y.fe n y.e).whnfCore false (y.a.d + vs.length) C σ₂ = .ok (w, σ₃)) (hw : σ₃.store.lbr w = 0) :
    stepsM K num n y Q ts vs (j + 1) E σ = (headTakeHF2 w bs >>= stepsM K num n y Q ts vs j) σ₃ := by
  have h := loop_value (K := K) (vs := vs) (n := n) (j := j) h0 hp h1
  rw [ite_eq_right (fun hne => hne hv), rm_bind h2, rm_bind h3] at h
  have h' : headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) (j + 1) E σ =
      (headTakeHF2 w bs >>= headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) j) σ₃ := by
    rw [h, lbrM_bind, ite_eq_right (fun hne => hne hw)]
  unfold stepsM
  show (headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) (j + 1) E σ) >>= _ = (headTakeHF2 w bs σ₃) >>= _
  rw [h']
  show ((headTakeHF2 w bs σ₃) >>= _) >>= _ = (headTakeHF2 w bs σ₃) >>= _
  cases headTakeHF2 w bs σ₃ <;> rfl

end Step

end ConLecheX86.F2.Prove.Head.WmHead
