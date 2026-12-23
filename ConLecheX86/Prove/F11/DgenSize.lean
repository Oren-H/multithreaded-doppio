import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.Tbl.CtModelAux
import ConLecheX86.Prove.F11.Blk.MemberCounts
import ConLecheX86.Prove.F11.View

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

/-- **Two counts below a third of the address space leave room for the major.** -/
theorem size_of_depths {a n D₀ D₁ : Nat} (h₀ : a ≤ D₀) (h₁ : n ≤ D₁) (hD₀ : 3 * D₀ < 2 ^ 32)
    (hD₁ : 3 * D₁ < 2 ^ 32) : a + n + 1 < 2 ^ 32 := by
  omega

/-! ## The store's bound on a forall spine -/

/-- The forall spine of a term: how many `∀` binders stand at its head. -/
def piSpine : ConLeche.Expr → Nat
  | .forallE _ b => piSpine b + 1
  | _ => 0

theorem three_piSpine_le {st : Store} (hwf : st.WF) :
    ∀ (h : Nat) {E : ConLeche.Expr}, st.decodeE h = some E → 3 * piSpine E ≤ h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro E hd
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp (WalkPureAux.viewE_isSome_of_decodeE (by rw [hd]; rfl))
    have hk := WalkPureAux.kids hwf hv
    have hsh := ConLecheX86.Link.Ind.decodeE_view_si' hwf hv hd
    cases w with
    | forallE ty b =>
      obtain ⟨T, B, -, hB, rfl⟩ := hsh
      have hb : b + 3 ≤ h := hk.2.2
      have := ih b (by (try simp only [Handle] at *); omega) hB
      simp only [piSpine]
      (try simp only [Handle] at *); omega
    | bvar i => subst hsh; simp [piSpine]
    | fvar idx ty => obtain ⟨T, -, rfl⟩ := hsh; simp [piSpine]
    | sort u => obtain ⟨U, -, rfl⟩ := hsh; simp [piSpine]
    | const n us => obtain ⟨N, Us, -, -, rfl⟩ := hsh; simp [piSpine]
    | app f a => obtain ⟨F, A, -, -, rfl⟩ := hsh; simp [piSpine]
    | lam ty b => obtain ⟨T, B, -, -, rfl⟩ := hsh; simp [piSpine]
    | letE ty v b => obtain ⟨T, W, B, -, -, -, rfl⟩ := hsh; simp [piSpine]
    | natLit n => subst hsh; simp [piSpine]
    | strLit x => obtain ⟨str, -, rfl⟩ := hsh; simp [piSpine]
    | proj sn i x => obtain ⟨N, X, -, -, rfl⟩ := hsh; simp [piSpine]

/-- **A forall spine of a decodable handle is below a third of the handle space** (`LiveE.lt32`: every node's
handle is below `2^32`). -/
theorem three_piSpine_lt {st : Store} (hwf : st.WF) {h : Nat} {E : ConLeche.Expr}
    (hd : st.decodeE h = some E) : 3 * piSpine E < 2 ^ 32 := by
  have hl : ConLecheX86.Prove.F7.LiveE st h := WalkPureAux.viewE_isSome_of_decodeE (by rw [hd]; rfl)
  have h32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hl
  have := three_piSpine_le hwf h hd
  (try simp only [Handle] at *); omega

/-! ## The count the model reads off a telescope (`piBinders`, as `piBindP`) -/

theorem three_piBindP_length_le {st : Store} (hwf : st.WF) :
    ∀ (h : Nat), 3 * (Blk.MC.piBindP st h).1.length ≤ h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    cases hv : st.viewE? h with
    | none =>
      rw [Blk.MC.piBindP.eq_1, hv]; simp
    | some w =>
      cases w
      case forallE ty b =>
        obtain ⟨-, hb3, -⟩ := Blk.MC.pi_body hwf hv
        rw [Blk.MC.piBindP_pi hv (by (try simp only [Handle] at *); omega)]
        have := ih b (by (try simp only [Handle] at *); omega)
        dsimp only
        rw [List.length_cons]
        (try simp only [Handle] at *); omega
      all_goals (rw [Blk.MC.piBindP_other hv (by intro _ _ hh; cases hh)]; simp)

/-- At a live handle (`LiveE.lt32`): `3 * |piBindP st h| < 2^32`. -/
theorem three_piBindP_length_lt {st : Store} (hwf : st.WF) {h : Nat}
    (hl : ConLecheX86.Prove.F7.LiveE st h) : 3 * (Blk.MC.piBindP st h).1.length < 2 ^ 32 := by
  have h32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hl
  have := three_piBindP_length_le hwf h
  (try simp only [Handle] at *); omega

/-- **One count below a third of the address space, one counted twice, still fit.** The companion of
`size_of_depths`, which has `a + n + 1` where this has `a + 2 * n`. -/
theorem size_of_depths2 {a n D₀ D₁ : Nat} (h₀ : a ≤ D₀) (h₁ : n ≤ D₁) (hD₀ : 3 * D₀ < 2 ^ 32)
    (hD₁ : 3 * D₁ < 2 ^ 32) : a + 2 * n < 2 ^ 32 := by
  omega

end ConLecheX86.Prove.F11.Dgen
