-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.Prove.F11.DgenSize

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.Prove.F11.Dgen

variable {σ : Type} [IndCtx σ]

/-! ## (a) `stripPis` really strips: a successful run needs that many nodes -/

omit [IndCtx σ] in
/-- A bind that failed in its first step. -/
theorem am_bind_err {α β ε : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s : σ} {e : ε}
    (h : x s = .error e) : (x >>= f) s = .error e := by
  show StateT.bind x f s = _
  unfold StateT.bind
  rw [h]
  rfl

omit [IndCtx σ] in
/-- A successful bind: the first step succeeded and the rest ran from its state. -/
theorem am_bind_cases {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ (a : α) (s1 : σ), x s = .ok (a, s1) ∧ f a s1 = .ok (b, s') := by
  revert h
  generalize hx : x s = r
  cases r with
  | error e => intro h; rw [am_bind_err hx] at h; exact nomatch h
  | ok as =>
    obtain ⟨a, s1⟩ := as
    intro h
    exact ⟨a, s1, rfl, by rw [Blk.MC.am_bind_ok hx] at h; exact h⟩

/-- `tagOf` at a dangling handle fails. -/
theorem tagOf_err {s : σ} {h : Handle} (hv : (IndCtx.store s).viewE? h = none) :
    ∃ e, (Ind.tagOf h : AM σ ETag) s = .error e := by
  rw [ExprOpsAux.tagOf_apply, hv]; exact ⟨_, rfl⟩

/-- **A successful `stripPis n h` run needs `n` `∀` nodes below `h`**, each 3 words or more below the one above
it, so `3 * n ≤ h`. -/
theorem three_stripPis_le {s : σ} (hwf : (IndCtx.store s).WF) :
    ∀ (n : Nat) (h : Handle) {q : List Handle × Handle} {s' : σ},
      (stripPis (σ := σ) n h) s = .ok (some q, s') → 3 * n ≤ h
  | 0, h, _, _, _ => by omega
  | n + 1, h, q, s', hr => by
    rw [stripPis.eq_2] at hr
    rcases hvs : (IndCtx.store s).viewE? h with _ | v
    · obtain ⟨e, he⟩ := tagOf_err (s := s) (h := h) hvs
      rw [am_bind_err he] at hr; exact nomatch hr
    · rw [Blk.MC.am_bind_ok (show (Ind.tagOf h : AM σ ETag) s = .ok (ExprOpsAux.tagV v, s) by
        rw [ExprOpsAux.tagOf_apply, hvs])] at hr
      cases v
      case forallE ty b =>
        obtain ⟨-, hb3, -⟩ := Blk.MC.pi_body hwf hvs
        simp only [ExprOpsAux.tagV, beq_self_eq_true, ↓reduceIte] at hr
        rw [Blk.MC.am_bind_ok (show (Ind.viewBind h : AM σ (Option (Handle × Handle))) s =
          .ok (some (ty, b), s) by rw [ExprOpsAux.viewBind_apply, hvs])] at hr
        dsimp only at hr
        obtain ⟨r, s2, hin, hr⟩ := am_bind_cases hr
        cases r with
        | none => simp [Pure.pure, StateT.pure, Except.pure] at hr
        | some p =>
          have := three_stripPis_le hwf n b hin
          (try simp only [Handle] at *); omega
      all_goals (simp only [ExprOpsAux.tagV] at hr; simp [Pure.pure, StateT.pure, Except.pure] at hr)

theorem nIdx_room_of_stripPis {s : σ} (hwf : (IndCtx.store s).WF) {mI rP : Nat} {ty : Handle}
    (hl : LiveE (IndCtx.store s) ty) {q : List Handle × Handle} {s' : σ}
    (hsp : (stripPis (σ := σ) mI ty) s = .ok (some q, s')) :
    ∃ D₁, mI - rP ≤ D₁ ∧ 3 * D₁ < 2 ^ 32 := by
  refine ⟨mI, by omega, ?_⟩
  have h32 := LiveE.lt32 hwf hl
  have := three_stripPis_le hwf mI ty hsp
  (try simp only [Handle] at *); omega

/-! ## (b) an outside class: the count is of the store -/

theorem nIdx_room_of_piBinders {s : σ} (hwf : (IndCtx.store s).WF) {ty : Handle}
    (hl : LiveE (IndCtx.store s) ty) {bs : List Handle} {e : Handle} {s' : σ}
    (hr : (piBinders (σ := σ) coreWalkFuel ty) s = .ok ((bs, e), s')) :
    ∃ D₁, bs.length ≤ D₁ ∧ 3 * D₁ < 2 ^ 32 := by
  have h32 := LiveE.lt32 hwf hl
  rw [Blk.MC.piBinders_core hwf hl h32] at hr
  have hb : Blk.MC.piBindP (IndCtx.store s) ty = (bs, e) := by
    injection hr with h1
    exact (Prod.mk.inj h1).1
  refine ⟨(Blk.MC.piBindP (IndCtx.store s) ty).1.length, ?_, three_piBindP_length_lt hwf hl⟩
  simp [hb]

end ConLecheX86.Prove.F11.Dgen
