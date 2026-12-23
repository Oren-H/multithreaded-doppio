import ConLecheX86.Prove.F5.Wscoped
import ConLecheX86.Prove.Walk.LiftGoC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F5.Wscoped2

/-! ## The model: monotone in the cursor -/

theorem andO_true {x : Option Bool} {y : Unit → Option Bool} (h : andO x y = some true) :
    x = some true ∧ y () = some true := by
  rcases x with _ | _ | _
  · simp [andO] at h
  · simp [andO] at h
  · exact ⟨rfl, h⟩

/-- **`wscopedBW` is monotone in the cursor** for the answer `true`. -/
theorem ws_mono {st : Store} : ∀ (h : Nat) {c0 c : Nat}, c0 ≤ c → wscopedBW st c0 h = some true →
    wscopedBW st c h = some true := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro c0 c hc hw
    cases hfv : st.hasFV h
    · exact Wscoped.ws_nofv hfv
    · rw [wscopedBW, hfv] at hw ⊢
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hw ⊢
      rcases hv : st.viewE? h with _ | v
      · rw [hv] at hw; simp at hw
      · rw [hv] at hw
        cases v with
        | bvar _ => rfl
        | sort _ => rfl
        | const _ _ => rfl
        | natLit _ => rfl
        | strLit _ => rfl
        | fvar i ty =>
          simp only at hw ⊢
          by_cases h1 : ty < h
          · rw [dif_pos h1] at hw ⊢
            by_cases h2 : i < c0
            · rw [if_pos h2] at hw; rw [if_pos (by omega)]; exact hw
            · rw [if_neg h2] at hw; simp at hw
          · rw [dif_neg h1] at hw; simp at hw
        | app f a =>
          simp only at hw ⊢
          by_cases h1 : f < h
          · by_cases h2 : a < h
            · rw [dif_pos h1, dif_pos h2] at hw ⊢
              obtain ⟨e1, e2⟩ := andO_true hw
              rw [ih f h1 hc e1]; exact ih a h2 hc e2
            · rw [dif_pos h1, dif_neg h2] at hw; simp at hw
          · rw [dif_neg h1] at hw; simp at hw
        | lam ty b =>
          simp only at hw ⊢
          by_cases h1 : ty < h
          · by_cases h2 : b < h
            · rw [dif_pos h1, dif_pos h2] at hw ⊢
              obtain ⟨e1, e2⟩ := andO_true hw
              rw [ih ty h1 hc e1]; exact ih b h2 hc e2
            · rw [dif_pos h1, dif_neg h2] at hw; simp at hw
          · rw [dif_neg h1] at hw; simp at hw
        | forallE ty b =>
          simp only at hw ⊢
          by_cases h1 : ty < h
          · by_cases h2 : b < h
            · rw [dif_pos h1, dif_pos h2] at hw ⊢
              obtain ⟨e1, e2⟩ := andO_true hw
              rw [ih ty h1 hc e1]; exact ih b h2 hc e2
            · rw [dif_pos h1, dif_neg h2] at hw; simp at hw
          · rw [dif_neg h1] at hw; simp at hw
        | letE ty v b =>
          simp only at hw ⊢
          by_cases h1 : ty < h
          · by_cases h2 : v < h
            · by_cases h3 : b < h
              · rw [dif_pos h1, dif_pos h2, dif_pos h3] at hw ⊢
                obtain ⟨e1, e2⟩ := andO_true hw
                obtain ⟨e2, e3⟩ := andO_true e2
                rw [ih ty h1 hc e1]
                show andO (wscopedBW st c v) (fun _ => wscopedBW st c b) = some true
                rw [ih v h2 hc e2]; exact ih b h3 hc e3
              · rw [dif_pos h1, dif_pos h2, dif_neg h3] at hw; simp at hw
            · rw [dif_pos h1, dif_neg h2] at hw; simp at hw
          · rw [dif_neg h1] at hw; simp at hw
        | proj _ _ e =>
          simp only at hw ⊢
          by_cases h1 : e < h
          · rw [dif_pos h1] at hw ⊢; exact ih e h1 hc hw
          · rw [dif_neg h1] at hw; simp at hw

/-! ## The memo of wscoped (kind 3, keys tagged by bit 63) -/

/-! ## The contracts -/

/-- The ghost values of a call of `wscoped` or `wscoped_go`. -/
structure WsArgs where
  st : Store
  img : StoreImg
  lim : BitVec 64
  lo : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  ws : List (BitVec 64)

variable [XHost]

end ConLecheX86.Prove.F5.Wscoped2
