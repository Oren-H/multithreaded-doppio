import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Leaf.FieldSorts

/-! ## Runs of the tier's monad -/

section Runs

variable {σ : Type} [IndCtx σ]
set_option linter.unusedSectionVars false

theorem AM.bind_ok {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s1 : σ} {v : α} (h : m s = .ok (v, s1)) :
    (m >>= f) s = f v s1 := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = _
  rw [h]; rfl

theorem AM.pure_bind {α β : Type} {v : α} {f : α → AM σ β} {s : σ} : ((pure v : AM σ α) >>= f) s = f v s := rfl

/-! ## The model's recursion, by `rfl` -/

/-! ## One field on the passing branches -/

variable {mode : ConLeche.CheckMode} {fe : EnvV} {isProp large : Bool} {s : Handle} {nP : Nat} {fvs idx : List Handle}
  {j : Nat} {fv a ty u : Handle} {s0 s1 s2 : σ}

/-! ## `fvarTypeD` of a live node -/

theorem fvarTypeD_fvar {i : Nat} (hv : (IndCtx.store s0).viewE? fv = some (.fvar i ty)) :
    (fvarTypeD fv : AM σ Handle) s0 = .ok (ty, s0) := by
  unfold fvarTypeD Ind.tagOf viewFVarTy getStore
  simp [bind, StateT.bind, pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
    Except.pure, hv]

theorem fvarTypeD_other {v : NodeE} (hv : (IndCtx.store s0).viewE? fv = some v) (hnf : ∀ i t, v ≠ .fvar i t) :
    (fvarTypeD fv : AM σ Handle) s0 = .ok (fv, s0) := by
  unfold fvarTypeD Ind.tagOf getStore
  cases v with
  | fvar i t => exact absurd rfl (hnf i t)
  | _ => simp [bind, StateT.bind, pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      Except.pure, hv]

end Runs

/-! ## Levels that decode -/

/-- A live level handle lies below `2^32`: `movl` keeps it. -/
theorem LiveL.lt32 {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveL st h) : h < 2 ^ 32 := by
  unfold LiveL Store.viewL? at hl
  split at hl
  · exact (handle_bounds hwf ‹_›).2
  · simp at hl

/-- A live level node of a well-formed store decodes. -/
theorem LiveL.decodes {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveL st h) : (st.decodeL h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv

/-- A level that decodes is a live level node. -/
theorem decodeL_live {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) : LiveL st h := by
  unfold LiveL
  rw [Store.decodeL.eq_def] at hd
  cases hc : st.viewL? h with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

/-- A level that decodes lies below `2^32`. -/
theorem decodeL_lt32 {st : Store} {h : Handle} (hwf : st.WF) (hd : (st.decodeL h).isSome) : h < 2 ^ 32 :=
  LiveL.lt32 hwf (decodeL_live hd)

/-- A level that decodes still decodes in a grown store. -/
theorem decodeL_isSome_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hd : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeL_ext hx hu]
  rfl

/-- **The level of a sort node of a well-formed store decodes.** -/
theorem sort_level_decodes {st : Store} (hwf : st.WF) {w u : Handle} (hv : st.viewE? w = some (.sort u)) :
    (st.decodeL u).isSome := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hd' : ((st.decodeL u).map ConLeche.Expr.sort).isSome := hd
  cases h : st.decodeL u with
  | none => rw [h] at hd'; simp at hd'
  | some _ => rfl

theorem ensureSortK_decodes {k : KnotH} {d : Nat} {i u : Handle} {σ σ' : RState}
    (h : ensureSortK k d i σ = .ok (u, σ')) (hwf : σ'.store.WF) : (σ'.store.decodeL u).isSome := by
  unfold ensureSortK at h
  cases hw : k.whnf d i σ with
  | error e =>
    rw [RM.bind_err hw] at h; cases h
  | ok p =>
    obtain ⟨w, σ1⟩ := p
    rw [RM.bind_ok hw] at h
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at h
    cases hv : σ1.store.viewE? w with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      cases v with
      | sort u' =>
        simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact sort_level_decodes hwf hv
      | _ => cases h

end ConLecheX86.Prove.F11.Leaf.FieldSorts
