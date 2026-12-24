import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.DefeqCtorT
import ConLecheX86.F2.Prove.F7.Mask.WalkAppM
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head.WmHead

/-! ## The spine -/

/-- An application is passed. -/
theorem spine_app {st : Store} {n : Nat} {e f a : Handle} (hv : st.viewE? e = some (.app f a)) (as : List Handle) (m : Nat) :
    headSpine st (n + 1) e as m = headSpine st n f (a :: as) (if st.hasFV e then m + 1 else m) := by
  rw [headSpine, hv]

/-- **One more argument**, while fewer than eight were passed. -/
theorem spine_arg {st : Store} {E e f a : Handle} {as : List Handle} {m : Nat} (h : headSpine st 8 E [] 0 = headSpine st (8 - as.length) e as m)
    (hv : st.viewE? e = some (.app f a)) (hl : as.length < 8) :
    headSpine st 8 E [] 0 = headSpine st (8 - (a :: as).length) f (a :: as) (if st.hasFV e then m + 1 else m) := by
  rw [h, show 8 - as.length = 8 - (a :: as).length + 1 by rw [List.length_cons]; omega, spine_app hv]

/-- **A ninth**: there is no piece. -/
theorem spine_full {st : Store} {E e f a : Handle} {as : List Handle} {m : Nat} (h : headSpine st 8 E [] 0 = headSpine st (8 - as.length) e as m)
    (hv : st.viewE? e = some (.app f a)) (hl : as.length = 8) : headSpine st 8 E [] 0 = none := by
  rw [h, hl, show 8 - 8 = 0 from rfl, headSpine, hv]

/-- **The head**: no application. -/
theorem spine_end {st : Store} {E e : Handle} {v : NodeE} {as : List Handle} {m : Nat} (h : headSpine st 8 E [] 0 = headSpine st (8 - as.length) e as m)
    (hv : st.viewE? e = some v) (hn : ∀ f a, v ≠ .app f a) : headSpine st 8 E [] 0 = some (e, as, m) := by
  rw [h]
  generalize 8 - as.length = n
  cases n <;> (rw [headSpine, hv]; cases v <;> first | rfl | exact absurd rfl (hn _ _))

/-- The parts of an application of the range 0 have the range 0. -/
theorem app_range {st : Store} (hwf : st.WF) {e f a : Handle} (hv : st.viewE? e = some (.app f a)) (h0 : st.lbr e = 0) : st.lbr f = 0 ∧ st.lbr a = 0 := by
  have h := ConLecheX86.F2.Prove.F7.Mask.lbr_app hwf hv
  rw [h0] at h
  omega

/-- The count of the applications with a variable is at most the count of the applications. -/
theorem spine_count {st : Store} {e a : Handle} {as : List Handle} {m : Nat} (h : m ≤ as.length) :
    (if st.hasFV e then m + 1 else m) ≤ (a :: as).length := by
  rw [List.length_cons]; split <;> omega

/-- Without a piece the loop is over. -/
theorem piece_none {fe : ConLecheX86.Model.EnvV} {num : Handle → Nat} {st : Store} {E : Handle} (h : headSpine st 8 E [] 0 = none) : headPiece fe num st E = none := by
  unfold headPiece; rw [h]

/-! ## The lambdas taken -/

/-- What `wm_head__take` holds: `i` of `n` places are used, `w` stands under them. -/
def Taken (st : Store) (n : Nat) (w₀ : Handle) (i : Nat) (w : Handle) : Prop :=
  takeLams st n w₀ = ((takeLams st (n - i) w).1, (takeLams st (n - i) w).2 + i)

/-- **One more lambda.** -/
theorem Taken.lam {st : Store} {n i : Nat} {w₀ w ty b : Handle} (h : Taken st n w₀ i w) (hi : i < n) (hv : st.viewE? w = some (.lam ty b)) : Taken st n w₀ (i + 1) b := by
  unfold Taken at h ⊢
  rw [h, show n - i = n - (i + 1) + 1 by omega, takeLams, hv]
  simp only [Nat.add_assoc, Nat.add_comm 1 i]

/-- **All places are used.** -/
theorem Taken.all {st : Store} {n i : Nat} {w₀ w : Handle} (h : Taken st n w₀ i w) (hi : i = n) : takeLams st n w₀ = (w, i) := by
  unfold Taken at h
  rw [h, hi, Nat.sub_self, takeLams, Nat.zero_add]

/-- **No lambda stands there.** -/
theorem Taken.stop {st : Store} {n i : Nat} {w₀ w : Handle} {v : NodeE} (h : Taken st n w₀ i w) (hv : st.viewE? w = some v) (hn : ∀ ty b, v ≠ .lam ty b) :
    takeLams st n w₀ = (w, i) := by
  unfold Taken at h
  rw [h]
  generalize n - i = k
  cases k with
  | zero => rw [takeLams, Nat.zero_add]
  | succ k => rw [takeLams, hv]; cases v <;> first | rfl | exact absurd rfl (hn _ _) | simp

end ConLecheX86.F2.Prove.Head.WmHead
