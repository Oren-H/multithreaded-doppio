import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.Tbl.CtModelAux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Tbl.CtModel

variable {σ : Type} [IndCtx σ]

/-! ## 1. The member loop -/

/-! ## 2. One table -/

/-- The `hasFV` read: the header bit, the state unchanged. -/
theorem hasFvarFast_ok {fuel : Nat} {s : σ} {e : Handle} (hl : LiveE (IndCtx.store s) e) :
    (hasFvarFast (σ := σ) fuel e).run s = .ok ((IndCtx.store s).hasFV e, s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  simp [hasFvarFast, getStore, hv, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind]

/-- The bound below saturation: the range field itself. -/
theorem looseBVarsBoundedFast_ok_cut {fuel k : Nat} {s : σ} {e : Handle} (hl : LiveE (IndCtx.store s) e)
    (hsat : (IndCtx.store s).lbr e ≠ satLbr) :
    (looseBVarsBoundedFast (σ := σ) fuel k e).run s = .ok (decide ((IndCtx.store s).lbr e ≤ k), s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  simp [looseBVarsBoundedFast, bvarB, getStore, hv, hsat, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]

set_option linter.unusedVariables false in
/-- The bound at saturation, `1 ≤ k < 2^32`: the negation of `has_loose_bvar_in(k, 2^32 - 1, e)`'s answer (M3b's
`looseBVarInS`, what `hasLooseBVarInH k (2^32 - 1) e` reads), the state unchanged. -/
theorem looseBVarsBoundedFast_ok_sat {k : Nat} {s : σ} {e : Handle} (hwf : (IndCtx.store s).WF)
    (hl : LiveE (IndCtx.store s) e) (hsat : (IndCtx.store s).lbr e = satLbr) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) :
    ∃ v, looseBVarInS (IndCtx.store s) (2 ^ 32 - 1) e k = some v ∧
      (looseBVarsBoundedFast (σ := σ) coreWalkFuel k e).run s = .ok (!v, s) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨E, hd⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  refine ⟨ConLeche.Expr.hasLooseBVarInP (2 ^ 32 - 1) E k, ConLecheX86.Link.pg_looseBVarInS_spec hwf hd, ?_⟩
  rw [CtModelAux.lbf_run hwf hl hd,
    CtModelAux.inP_eq (N := 2 ^ 16) (by decide) E (CtModelAux.bvarsLt_of_decode hwf hd) k, Bool.not_not]

/-- The bound at `k ≥ 2^32`: true (every bvar index of the store is `< 2^16`, `Node.fits`). -/
theorem looseBVarsBoundedFast_ok_big {k : Nat} {s : σ} {e : Handle} (hwf : (IndCtx.store s).WF)
    (hl : LiveE (IndCtx.store s) e) (hk : 2 ^ 32 ≤ k) :
    (looseBVarsBoundedFast (σ := σ) coreWalkFuel k e).run s = .ok (true, s) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨E, hd⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have h16 : (2 : Nat) ^ 16 ≤ 2 ^ 32 := by decide
  rw [CtModelAux.lbf_run hwf hl hd, decide_eq_true
    (Nat.le_trans (CtModelAux.bvarBound_le E (CtModelAux.bvarsLt_of_decode hwf hd)) (Nat.le_trans h16 hk))]

end ConLecheX86.Prove.F11.Tbl.CtModel
