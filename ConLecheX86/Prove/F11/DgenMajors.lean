import ConLecheX86.Prove.F11.DgenNIdx

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.Prove.F11.Dgen

variable {σ : Type} [IndCtx σ]

/-- **An accepting `piBinders` has a live argument**: its first step is `tagOf h`, which fails at a dangling
handle; at no fuel it fails outright. -/
theorem piBinders_arg_live : ∀ (fuel : Nat) {h : Handle} {p : List Handle × Handle} {s s2 : σ},
    (piBinders fuel h : AM σ (List Handle × Handle)) s = .ok (p, s2) → LiveE (IndCtx.store s) h := by
  intro fuel
  cases fuel with
  | zero => intro h p s s2 hrun; exact absurd hrun (fun hc => ExprOpsAux.fail_ok hc)
  | succ n =>
    intro h p s s2 hrun
    simp only [piBinders] at hrun
    obtain ⟨tg, sa, h0, -⟩ := ExprOpsAux.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h0
    simp only [LiveE, hv, Option.isSome_some]

/-- **The OUTSIDE arm's count, in the room form**: the binders `piBinders` strips at the model's own walk
fuel from a handle of a well-formed store.  This is what `targetOutsideInst` returns as `nIdx`. -/
theorem piBinders_room {s s2 : σ} (hwf : (IndCtx.store s).WF) {ty : Handle} {bs : List Handle} {e : Handle}
    (hr : (piBinders (σ := σ) coreWalkFuel ty) s = .ok ((bs, e), s2)) :
    ∃ D₁, bs.length ≤ D₁ ∧ 3 * D₁ < 2 ^ 32 :=
  nIdx_room_of_piBinders hwf (piBinders_arg_live coreWalkFuel hr) hr

/-- **`genIn_size_of_classRead_D`'s `h₁` from one statement per major**: the class index only picks a major
out of the list, so a bound at every major of the list is the bound the size conjunct asks for. -/
theorem genIn_h1_of_majors {rc : List Nat} {ms : List TargetMajor}
    (h : ∀ M ∈ ms, ∃ D₁, M.nIdx ≤ D₁ ∧ 3 * D₁ < 2 ^ 32) :
    ∀ c ∈ rc, ∀ M, ms[c]? = some M → ∃ D₁, M.nIdx ≤ D₁ ∧ 3 * D₁ < 2 ^ 32 :=
  fun _ _ M hM => h M (List.mem_of_getElem? hM)

theorem blockCounts_room {nPd k nC nR : Nat} {cvT : CValH} {r : Option (Nat × Nat)} {a d : Nat} {s s' : σ}
    (hwf : (IndCtx.store s).WF)
    (hr : ∀ mI rP, r = some (mI, rP) → ∃ D, mI - rP ≤ D ∧ 3 * D < 2 ^ 32)
    (hrun : (blockCounts (σ := σ) nPd k nC nR cvT r) s = .ok (.ok (a, d), s')) :
    ∃ D, d ≤ D ∧ 3 * D < 2 ^ 32 := by
  simp only [blockCounts] at hrun
  obtain ⟨q, s1, h1, h2⟩ := ExprOpsAux.bind_ok hrun
  obtain ⟨bs, res⟩ := q
  dsimp only at h2
  obtain ⟨v, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
  cases v
  case sort u =>
    dsimp only at h4
    split at h4
    · obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h4
      simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      obtain ⟨D, hD1, hD2⟩ := piBinders_room hwf h1
      exact ⟨D, by omega, hD2⟩
    · exact absurd (ExprOpsAux.pure_ok h4).1 (by simp)
  all_goals
    dsimp only at h4
    cases hrv : r with
    | none => rw [hrv] at h4; exact absurd (ExprOpsAux.pure_ok h4).1 (by simp)
    | some mrp =>
      obtain ⟨mI, rP⟩ := mrp
      rw [hrv] at h4
      dsimp only at h4
      obtain ⟨ck, s3, -, h5⟩ := ExprOpsAux.bind_ok h4
      split at h5
      · exact absurd (ExprOpsAux.pure_ok h5).1 (by simp)
      · split at h5
        · obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h5
          simp only [Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact hr mI rP hrv
        · split at h5
          · obtain ⟨w1, s4, -, h6⟩ := ExprOpsAux.bind_ok h5
            obtain ⟨w2, s5, -, h7⟩ := ExprOpsAux.bind_ok h6
            split at h7
            · obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h7
              simp only [Except.ok.injEq, Prod.mk.injEq] at he
              obtain ⟨-, rfl⟩ := he
              exact hr mI rP hrv
            · exact absurd (ExprOpsAux.pure_ok h7).1 (by simp)
          · exact absurd (ExprOpsAux.pure_ok h5).1 (by simp)

end ConLecheX86.Prove.F11.Dgen
