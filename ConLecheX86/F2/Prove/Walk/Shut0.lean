import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## A child's bound -/

open ConLecheX86.F2.Prove.Walk.GoM (Kid)

/-- A child at its parent's own depth. -/
def KidS : NodeE → Nat → Prop
  | .app f a, c => c = f ∨ c = a
  | .lam ty _, c => c = ty ∨ False
  | .forallE ty _, c => c = ty ∨ False
  | .letE ty v _, c => c = ty ∨ c = v ∨ False
  | .proj _ _ e, c => c = e
  | _, _ => False

/-- **A child is bounded by one more than its parent** (a binder's body needs it). -/
theorem kid_bound {st : Store} {h c : Nat} {v : NodeE} {E Ec : Expr} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some v) (hk : Kid v c) (hc : st.decodeE c = some Ec) {m : Nat} (hE : E.looseBVarsBounded m = true) :
    Ec.looseBVarsBounded (m + 1) = true := by
  rw [decodeE.eq_def] at hd
  cases v with
  | app f a =>
    simp only [hv] at hd
    by_cases h1 : f < h
    · by_cases h2 : a < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE.1
        · rw [hc] at hy; cases hy; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | lam ty b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : b < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE.1
        · rw [hc] at hy; cases hy; exact hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | forallE ty b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : b < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE.1
        · rw [hc] at hy; cases hy; exact hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | letE ty w b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : w < h
      · by_cases h3 : b < h
        · simp only [dif_pos h1, dif_pos h2, dif_pos h3, opt3_eq_some] at hd
          obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hd
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
          rcases hk with rfl | rfl | rfl
          · rw [hc] at hx; cases hx; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE.1.1
          · rw [hc] at hy; cases hy; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE.1.2
          · rw [hc] at hz; cases hz; exact hE.2
        · simp [h1, h2, h3] at hd
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | proj sn i e =>
    simp only [hv] at hd
    by_cases h1 : e < h
    · simp only [dif_pos h1, opt2_eq_some] at hd
      obtain ⟨x, y, -, hy, rfl⟩ := hd
      simp only [Expr.looseBVarsBounded] at hE
      obtain rfl : c = e := hk
      rw [hc] at hy; cases hy; exact Expr.looseBVarsBounded_mono (Nat.le_succ _) hE
    · simp [h1] at hd
  | _ => exact hk.elim

/-- **A child at the same depth is bounded as its parent.** -/
theorem kid_boundS {st : Store} {h c : Nat} {v : NodeE} {E Ec : Expr} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some v) (hk : KidS v c) (hc : st.decodeE c = some Ec) {m : Nat} (hE : E.looseBVarsBounded m = true) :
    Ec.looseBVarsBounded m = true := by
  rw [decodeE.eq_def] at hd
  cases v with
  | app f a =>
    simp only [hv] at hd
    by_cases h1 : f < h
    · by_cases h2 : a < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact hE.1
        · rw [hc] at hy; cases hy; exact hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | lam ty b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : b < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
        rcases hk with rfl | hk
        · rw [hc] at hx; cases hx; exact hE.1
        · exact hk.elim
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | forallE ty b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : b < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
        rcases hk with rfl | hk
        · rw [hc] at hx; cases hx; exact hE.1
        · exact hk.elim
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | letE ty w b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : w < h
      · by_cases h3 : b < h
        · simp only [dif_pos h1, dif_pos h2, dif_pos h3, opt3_eq_some] at hd
          obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hd
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hE
          rcases hk with rfl | rfl | hk
          · rw [hc] at hx; cases hx; exact hE.1.1
          · rw [hc] at hy; cases hy; exact hE.1.2
          · exact hk.elim
        · simp [h1, h2, h3] at hd
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | proj sn i e =>
    simp only [hv] at hd
    by_cases h1 : e < h
    · simp only [dif_pos h1, opt2_eq_some] at hd
      obtain ⟨x, y, -, hy, rfl⟩ := hd
      simp only [Expr.looseBVarsBounded] at hE
      obtain rfl : c = e := hk
      rw [hc] at hy; cases hy; exact hE
    · simp [h1] at hd
  | _ => exact hk.elim

end ConLecheX86.F2.Prove.Walk.GoN

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The values -/

/-- **The first `b` of `n` values are shut**: their stored range is 0. A variable at the place `i` past the cutoff names the value `n - 1 - i`. -/
def Shut0 (st : Store) (args : Array Handle) (n b : Nat) : Prop := ∀ i, i < b → ∀ w, args[n - 1 - i]? = some w → lbrCut st w 0 = true

/-- The shut values in a larger store. -/
theorem Shut0.ext {As : Array Expr} {args : Array Handle} {n b : Nat} {st st' : Store} (h : Shut0 st args n b) (ha : ArgsDec st args As) (hx : Ext st st') :
    Shut0 st' args n b := by
  intro i hi w hw
  obtain ⟨hs, hd⟩ := ha
  have hj : n - 1 - i < args.size := by
    rcases Nat.lt_or_ge (n - 1 - i) args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hw; cases hw
  have hw' := hw
  rw [Array.getElem?_eq_getElem hj] at hw'
  have e := Option.some.inj hw'
  rw [lbrCut_ext hx (e ▸ hd _ hj (hs ▸ hj))]
  exact h i hi w hw

/-- **A variable of a node that fits names a shut value**, which is cut at every depth. -/
theorem Shut0.at {args : Array Handle} {n b : Nat} {st : Store} (h : Shut0 st args n b) {j : Nat} (hj : j < b) {w : Handle} (hw : args[n - 1 - j]? = some w) (d : Nat) :
    lbrCut st w d = true := ConLecheX86.F2.Prove.Walk.GoM.lbrCut_zero d (h j hj w hw)

/-- **The variable of a node that fits**: past the cutoff `d`, its place is below `b`. -/
theorem bvar_below {st : Store} (hwf : st.WF) {h : Handle} {i d b : Nat} (hv : st.viewE? h = some (.bvar i)) {E : Expr} (hd : st.decodeE h = some E)
    (hb : E.looseBVarsBounded (d + b) = true) (hdi : d ≤ i) : i - d < b := by
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  obtain rfl := Option.some.inj hd
  simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
  omega

end ConLecheX86.F2.Prove.Walk.Wn
