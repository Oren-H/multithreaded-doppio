-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.CtxF2
import ConLecheX86.M3k.ContextRen
import ConLecheX86.M3b.Infer
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

/-! ## Runs -/

theorem run_bind_ok {α β : Type} {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α} (h : m σ = .ok (v, σ₁)) : (m >>= f) σ = f v σ₁ := by
  show StateT.bind m f σ = _
  simp only [StateT.bind, h]; rfl

theorem run_bind_congr {α β : Type} {m m' : RM α} {f : α → RM β} {σ : RState} (e : m σ = m' σ) : (m >>= f) σ = (m' >>= f) σ := by
  show StateT.bind m f σ = StateT.bind m' f σ
  simp only [StateT.bind, e]

theorem findC_run (fe : EnvV) (n : H) (σ : RState) : findC fe n σ = .ok (fe.findV σ.store n, σ) := rfl

theorem levelOf_run {h : H} {σ : RState} {u : ConLeche.Level} (hd : σ.store.decodeL h = some u) : levelOf h σ = .ok (u, σ) := by
  show ((match σ.store.decodeL h with | some u => pure u | none => throw Stop.exhausted : RM Level)) σ = _
  rw [hd]; rfl

theorem viewE_run {h : H} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) : viewE h σ = .ok (v, σ) := by
  show ((match σ.store.viewE? h with | some v => pure v | none => throw Stop.exhausted : RM NodeE)) σ = _
  rw [hv]; rfl

theorem view_run {h : H} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := by
  delta Red.view Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hv, pure, StateT.pure, Except.pure, Except.bind]

/-- The level of a sort node, `none` for any other node. -/
def sortOf : NodeE → Option H
  | .sort s => some s
  | _ => none

/-- `formerResSortH`: the pi result `r` read, then its node. -/
theorem formerRes_run {ty r : H} {σ : RState} {v : NodeE} (hr : Red.piResultS σ.store ty = some r) (hv : σ.store.viewE? r = some v) :
    formerResSortH ty σ = .ok (sortOf v, σ) := by
  show (do
    let r ← Red.readS (Red.piResultS · ty)
    match ← Red.view r with
    | .sort s => pure (some s)
    | _ => pure none) σ = _
  have h1 : Red.readS (Red.piResultS · ty) σ = .ok (r, σ) := by
    delta Red.readS
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hr, pure, StateT.pure, Except.pure, Except.bind]
  rw [run_bind_ok h1, run_bind_ok (view_run hv)]
  cases v <;> rfl

/-! ## The guard, cut by the text's calls -/

section SortPart
variable {k : KnotH} {fe : EnvV} {D : Nat} {en : ProjEntryH} {us : H} {σ σ₁ : RState} {cvT : CValH} {caps : IndCapsH}

/-- What follows `projGuardSortH` in `checkProjGuardH`. -/
noncomputable def afterSort (k : KnotH) (fe : EnvV) (D : Nat) (en : ProjEntryH) (us : H) (b? : Option ConLeche.Level) : RM Unit :=
  match b? with
  | none => pure ()
  | some gs => checkProjRowsHF2 k fe D en us gs

/-- **The structure's record found**: the sort part, then the rows. -/
theorem guard_found (h : fe.findV σ.store en.structName = some (.indInfo cvT caps)) :
    checkProjGuardHF2 k fe D en us σ = (projGuardSortHF2 k D cvT caps us >>= afterSort k fe D en us) σ := by
  show (do
    match ← findC fe en.structName with
    | some (.indInfo cvT caps) => do
      let b? ← projGuardSortHF2 k D cvT caps us
      match b? with
      | none => pure ()
      | some guardSort => checkProjRowsHF2 k fe D en us guardSort
    | _ => failE (.invalid "projection from a propositional structure must be a proposition")) σ = _
  rw [run_bind_ok (findC_run fe en.structName σ), h]
  rfl

/-- What follows the level instantiation of the structure's type: `former_sort_loop` and the never test. -/
noncomputable def formerPart (k : KnotH) (D : Nat) (caps : IndCapsH) (ty : H) : RM (Option ConLeche.Level) := do
  let o ← formerSortLoopHF2 k D (caps.nparams + caps.nIdx) ty
  match o with
  | some s => do
    let sL ← levelOf s
    pure (if (Level.zeronessOf sL).isNever then none else some sL)
  | none => failE (.invalid "projection from a structure whose type reaches no sort")

theorem sortPart_eq : projGuardSortHF2 k D cvT caps us = (formerResSortH cvT.type >>= fun o => match o with
    | some s => levelOf s >>= fun sL => pure (if sL.isAlwaysZero then some Level.zero else none)
    | none => instLevelParamsHF2 cvT.lps us cvT.type >>= formerPart k D caps) := rfl

/-- **A stored type whose pi result is a sort** (`infer_guard__gresend`): the always-zero test, no step. -/
theorem sortPart_sort {r s : H} {sL : ConLeche.Level} (hr : Red.piResultS σ.store cvT.type = some r) (hv : σ.store.viewE? r = some (.sort s))
    (hd : σ.store.decodeL s = some sL) : projGuardSortHF2 k D cvT caps us σ = .ok ((if sL.isAlwaysZero then some Level.zero else none), σ) := by
  rw [sortPart_eq, run_bind_ok (formerRes_run hr hv)]
  show (levelOf s >>= fun sL => pure (if sL.isAlwaysZero then some Level.zero else none)) σ = _
  rw [run_bind_ok (levelOf_run hd)]
  rfl

/-- **A stored type whose pi result is no sort** (`infer_guard__gformer`). -/
theorem sortPart_former {r : H} {v : NodeE} (hr : Red.piResultS σ.store cvT.type = some r) (hv : σ.store.viewE? r = some v) (hns : ∀ s, v ≠ .sort s) :
    projGuardSortHF2 k D cvT caps us σ = (instLevelParamsHF2 cvT.lps us cvT.type >>= formerPart k D caps) σ := by
  rw [sortPart_eq, run_bind_ok (formerRes_run hr hv)]
  have : sortOf v = none := by
    cases v with
    | sort s => exact absurd rfl (hns s)
    | _ => rfl
  rw [this]

/-- `former_sort_loop`'s answer `some o` with `o` decoding to `oL`: never → `none`, else `some oL`. -/
theorem formerPart_some {ty o : H} {oL : ConLeche.Level} (hf : formerSortLoopHF2 k D (caps.nparams + caps.nIdx) ty σ = .ok (some o, σ₁))
    (hd : σ₁.store.decodeL o = some oL) : formerPart k D caps ty σ = .ok ((if (Level.zeronessOf oL).isNever then none else some oL), σ₁) := by
  unfold formerPart
  rw [run_bind_ok hf]
  show (levelOf o >>= fun sL => pure (if (Level.zeronessOf sL).isNever then none else some sL)) σ₁ = _
  rw [run_bind_ok (levelOf_run hd)]
  rfl

/-- What follows the constructor's level-instantiated type. -/
noncomputable def rowsTail (k : KnotH) (D : Nat) (en : ProjEntryH) (gs : ConLeche.Level) (cty : H) : RM Unit := projGuardHF2 k gs D en.numParams en.idx cty

/-- **The rows part with the constructor found** (`infer_guard__grows`: `env_find`, then `inst_lparams` of the constructor's record). -/
theorem rowsPart_found {gs : ConLeche.Level} {ci : CInfoH} (h : fe.findV σ.store en.ctor = some ci) :
    checkProjRowsHF2 k fe D en us gs σ = (instLevelParamsHF2 ci.cv.lps us ci.cv.type >>= rowsTail k D en gs) σ := by
  show (do
    match ← findC fe en.ctor with
    | some _ => do
      let cty ← constTyOfHF2 fe en.ctor us
      projGuardHF2 k gs D en.numParams en.idx cty
    | none => failE (.invalid "projection from a propositional structure must be a proposition")) σ = _
  rw [run_bind_ok (findC_run fe en.ctor σ), h]
  show (constTyOfHF2 fe en.ctor us >>= rowsTail k D en gs) σ = _
  refine run_bind_congr ?_
  show (findC fe en.ctor >>= fun o => match o with
    | some ci => instLevelParamsHF2 ci.cv.lps us ci.cv.type
    | none => failE (.internal "constTyAtM: unknown constant")) σ = _
  rw [run_bind_ok (findC_run fe en.ctor σ), h]

end SortPart

/-! ## What follows the parameters -/

section Rows
variable {k : KnotH} {gs : ConLeche.Level} {D nP idx : Nat} {acc rows : List H} {r e dom body : H} {m j d n : Nat} {σ : RState} {v : NodeE}
  {C : List H → H → RM Unit} {C' : List H → RM Unit}

/-- The rows' check: all rows at one depth. -/
noncomputable abbrev askK (k : KnotH) (gs : ConLeche.Level) (D nP idx : Nat) : List H → RM Unit := checkGuardRowsH k gs (D + nP + idx)

/-- The slow case's start (`infer_guard__gslow`): the residual substituted, then the fields' loop. -/
noncomputable def slowK (k : KnotH) (gs : ConLeche.Level) (D nP idx : Nat) (acc : List H) (r : H) : RM Unit := do
  let r' ← instListHF2 r acc
  guardRowsHF2 (askK k gs D nP idx) [] idx (D + nP) r'

/-- `projGuardFastH m j e` and what follows it (`r` the raw residual it started from). -/
noncomputable def fastK (k : KnotH) (gs : ConLeche.Level) (D nP idx : Nat) (acc : List H) (r : H) (m j : Nat) (e : H) : RM Unit := do
  match ← projGuardFastH m j e with
  | some dom =>
    let t ← instListHF2 dom acc idx
    askK k gs D nP idx [t]
  | none => slowK k gs D nP idx acc r

/-- What follows the parameters' loop. -/
noncomputable def afterOpen (k : KnotH) (gs : ConLeche.Level) (D nP idx : Nat) (acc : List H) (r : H) : RM Unit := fastK k gs D nP idx acc r idx 0 r

/-! ## The parameters' loop (`infer_guard__gopen`) -/

theorem openPis_succ : openPisHF2 C acc (n + 1) e d = (viewE e >>= fun v => match v with
    | .forallE dom body => instListHF2 dom acc >>= fun t => withOpenF2 d t fun fv => openPisHF2 C (fv :: acc) n body (d + 1)
    | _ => guardFewH) := rfl

/-- A binder: its domain instantiated, then opened. -/
theorem openPis_pi (hv : σ.store.viewE? e = some (.forallE dom body)) :
    openPisHF2 C acc (n + 1) e d σ = (instListHF2 dom acc >>= fun t => withOpenF2 d t fun fv => openPisHF2 C (fv :: acc) n body (d + 1)) σ := by
  rw [openPis_succ, run_bind_ok (viewE_run hv)]

/-! ## The read-only tests -/

/-- `hasLooseBVarInH d w e` from the reader's answer (`has_loose_bvar_in`'s model). -/
theorem hlbi_run {d w : Nat} {e : H} {b : Bool} (hb : (if w = 0 then some false else looseBVarInS σ.store w e d) = some b) : hasLooseBVarInH d w e σ = .ok (b, σ) := by
  by_cases hw : w = 0
  · subst hw
    simp only [ite_true, Option.some.injEq] at hb
    subst hb
    rfl
  · simp only [hw, ite_false] at hb
    show (if w = 0 then pure false else Red.readS (looseBVarInS · w e d) : RM Bool) σ = _
    rw [ite_eq_right hw]
    delta Red.readS
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, pure, StateT.pure, Except.pure, Except.bind]

/-- `hasLooseBVarBH i e` from the reader's answer (`has_loose_bvar`'s model). -/
theorem hlb_run {i : Nat} {e : H} {b : Bool} (hb : looseBVarBS σ.store e i = some b) : hasLooseBVarBH i e σ = .ok (b, σ) := by
  show Red.readS (looseBVarBS · e i) σ = _
  delta Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, pure, StateT.pure, Except.pure, Except.bind]

/-! ## The fast case (`infer_guard__gfast`, `infer_guard__gfastlast`) -/

theorem fastGo_zero (j : Nat) (e : H) : projGuardFastH 0 j e = (viewE e >>= fun v => match v with
    | .forallE dom _ => hasLooseBVarInH 0 j e >>= fun b => if b then pure none else pure (some dom)
    | _ => pure none) := rfl

theorem fastGo_succ (k j : Nat) (e : H) : projGuardFastH (k + 1) j e = (viewE e >>= fun v => match v with
    | .forallE dom body => hasLooseBVarInH 0 j dom >>= fun b => if b then pure none else projGuardFastH k (j + 1) body
    | _ => pure none) := rfl

theorem fastK_none (h : projGuardFastH m j e σ = .ok (none, σ)) : fastK k gs D nP idx acc r m j e σ = slowK k gs D nP idx acc r σ := by
  unfold fastK; rw [run_bind_ok h]

/-- Not a binder: the slow case. -/
theorem fastK_notpi (hv : σ.store.viewE? e = some v) (hnp : ∀ a b, v ≠ .forallE a b) : fastK k gs D nP idx acc r m j e σ = slowK k gs D nP idx acc r σ := by
  refine fastK_none ?_
  rcases m with _ | m
  · rw [fastGo_zero, run_bind_ok (viewE_run hv)]
    cases v with
    | forallE a b => exact absurd rfl (hnp a b)
    | _ => rfl
  · rw [fastGo_succ, run_bind_ok (viewE_run hv)]
    cases v with
    | forallE a b => exact absurd rfl (hnp a b)
    | _ => rfl

/-- A field before the projected one whose type mentions an earlier field: the slow case. -/
theorem fastK_succ_true (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j dom σ = .ok (true, σ)) :
    fastK k gs D nP idx acc r (m + 1) j e σ = slowK k gs D nP idx acc r σ := by
  refine fastK_none ?_
  rw [fastGo_succ, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-- A field before the projected one that passes: the next field. -/
theorem fastK_succ_false (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j dom σ = .ok (false, σ)) :
    fastK k gs D nP idx acc r (m + 1) j e σ = fastK k gs D nP idx acc r m (j + 1) body σ := by
  unfold fastK
  refine run_bind_congr ?_
  rw [fastGo_succ, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-- The projected field, its window test true: the slow case. -/
theorem fastK_zero_true (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j e σ = .ok (true, σ)) :
    fastK k gs D nP idx acc r 0 j e σ = slowK k gs D nP idx acc r σ := by
  refine fastK_none ?_
  rw [fastGo_zero, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-- The projected field, its window test false: ONE row, the field's domain with the parameters substituted. -/
theorem fastK_zero_false (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j e σ = .ok (false, σ)) :
    fastK k gs D nP idx acc r 0 j e σ = (instListHF2 dom acc idx >>= fun t => askK k gs D nP idx [t]) σ := by
  have h0 : projGuardFastH 0 j e σ = .ok (some dom, σ) := by
    rw [fastGo_zero, run_bind_ok (viewE_run hv)]
    exact run_bind_ok hb
  unfold fastK; rw [run_bind_ok h0]

theorem goRows_zero : guardRowsHF2 C' rows 0 d e = (viewE e >>= fun v => match v with
    | .forallE dom _ => C' (dom :: rows).reverse
    | _ => guardFewH) := rfl

theorem goRows_succ : guardRowsHF2 C' rows (m + 1) d e = (viewE e >>= fun v => match v with
    | .forallE dom body => hasLooseBVarBH 0 body >>= fun b =>
        if b then withOpenF2 d dom fun fv => inst1HF2 body fv >>= fun b' => guardRowsHF2 C' (dom :: rows) m (d + 1) b'
        else guardRowsHF2 C' rows m (d + 1) body
    | _ => guardFewH) := rfl

/-- The projected field: the last row, then the check. -/
theorem goRows_last (hv : σ.store.viewE? e = some (.forallE dom body)) : guardRowsHF2 C' rows 0 d e σ = C' (dom :: rows).reverse σ := by
  rw [goRows_zero, run_bind_ok (viewE_run hv)]

/-- A field the rest does not use: stepped over. -/
theorem goRows_skip (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarBH 0 body σ = .ok (false, σ)) :
    guardRowsHF2 C' rows (m + 1) d e σ = guardRowsHF2 C' rows m (d + 1) body σ := by
  rw [goRows_succ, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-- A field the rest uses: a row, then opened. -/
theorem goRows_row (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarBH 0 body σ = .ok (true, σ)) :
    guardRowsHF2 C' rows (m + 1) d e σ = (withOpenF2 d dom fun fv => inst1HF2 body fv >>= fun b' => guardRowsHF2 C' (dom :: rows) m (d + 1) b') σ := by
  rw [goRows_succ, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-! ## The rows' check (`infer_guard__gcloop`) -/

/-- One row passes: its domain's io type `t`, its normal form `w` a sort `u` decoding to `uL`, `zeroWhereZero` true. -/
theorem checkRows_pass {t w u : H} {rest : List H} {σ₁ σ₂ : RState} {uL : Level} (hi : k.inferIO d dom σ = .ok (t, σ₁)) (hw : k.whnf d t σ₁ = .ok (w, σ₂))
    (hv : σ₂.store.viewE? w = some (.sort u)) (hd : σ₂.store.decodeL u = some uL) (hz : Level.zeroWhereZero gs uL = true) :
    checkGuardRowsH k gs d (dom :: rest) σ = checkGuardRowsH k gs d rest σ₂ := by
  show (do
      let t ← k.inferIO d dom
      let w ← k.whnf d t
      match ← viewE w with
      | .sort u => do
        let uL ← levelOf u
        unless Level.zeroWhereZero gs uL do
          failE (.invalid "projection from a propositional structure must be a proposition")
        checkGuardRowsH k gs d rest
      | _ => failE (.invalid "expected a sort")) σ = _
  rw [run_bind_ok hi, run_bind_ok hw, run_bind_ok (viewE_run hv)]
  dsimp only
  rw [run_bind_ok (levelOf_run hd)]
  simp only [hz, ↓reduceIte]

end Rows

/-! ## The equation under the open binders -/

section Under
variable {α : Type} {W : Store → Prop} {G : List Handle} {E : Except Stop (α × RState)} {σ σ₁ : RState} {d : Nat} {T v : Handle} {body : Handle → RM α}

/-- **The equation at a cut**: the whole run `E` is `X` from the state `σ`, and behind it `G` stands open again. Before the first opening nothing has to be put back. -/
def RunsTo (E : Except Stop (α × RState)) (G : List Handle) (X : RM α) (σ : RState) : Prop := E = under G X σ ∨ (E = X σ ∧ σ.store.ctx = G)

variable {X Y : RM α}

theorem RunsTo.start (X : RM α) (σ : RState) : RunsTo (X σ) σ.store.ctx X σ := .inr ⟨rfl, rfl⟩

/-- The model goes on from a grown state. -/
theorem RunsTo.step (h : RunsTo E G X σ) (e : X σ = Y σ₁) (hx : σ.store.Ext σ₁.store) : RunsTo E G Y σ₁ := by
  rcases h with h | ⟨h, hc⟩
  · exact .inl (h.trans (under_congr e))
  · exact .inr ⟨h.trans e, hx.ctx.trans hc⟩

/-- The model rewritten where it stands. -/
theorem RunsTo.same (h : RunsTo E G X σ) (e : X σ = Y σ) : RunsTo E G Y σ := h.step e (Store.Ext.refl _)

/-- A callee's answer taken. -/
theorem RunsTo.bind {β : Type} {c : RM β} {f : β → RM α} {b : β} (h : RunsTo E G (c >>= f) σ) (hc : c σ = .ok (b, σ₁)) (hx : σ.store.Ext σ₁.store) :
    RunsTo E G (f b) σ₁ := h.step (run_bind_ok hc) hx

/-- **One opening of the machine**: the body at the state with the new variable open. -/
theorem RunsTo.opened (h : RunsTo E G (withOpenF2 d T body) σ) (hop : OpenOK W opF2) (hs : σ.strict = false) (hw : W σ.store)
    (hT : (σ.store.viewE? T).isSome) (hr : openC opF2 d T true σ = .ok (v, σ₁)) :
    RunsTo E G (body v) (putCtx σ₁ (ctxAt d v σ.store.ctx)) := by
  have e := withOpenG_eq hop (body := body) hs hw hT hr
  rcases h with h | ⟨h, hc⟩
  · exact .inl (h.trans (under_step e))
  · exact .inl (h.trans (hc ▸ e))

/-- **The end**: the answer, and what was open at the call. -/
theorem RunsTo.done {a : α} (h : RunsTo E G X σ) (hX : X σ = .ok (a, σ₁)) (hx : σ.store.Ext σ₁.store) : E = .ok (a, putCtx σ₁ G) := by
  rcases h with h | ⟨h, hc⟩
  · exact h.trans (under_ok hX)
  · have e : putCtx σ₁ G = σ₁ := by rw [← hc, ← hx.ctx]; exact putCtx_self _
    rw [e]; exact h.trans hX

/-- What a state with other variables open is to the call's state: grown but for what is open. -/
def Grown (s : Store) (σ : RState) : Prop := s.Ext (putCtx σ s.ctx).store

theorem Grown.refl (σ : RState) : Grown σ.store σ := Store.Ext.refl _

/-- Behind a callee. -/
theorem Grown.step {s : Store} (h : Grown s σ) (hx : σ.store.Ext σ₁.store) : Grown s σ₁ := Store.Ext.trans h (hx.withCtx s.ctx)

/-- With other variables open. -/
theorem Grown.put {s : Store} (h : Grown s σ) (G' : List Handle) : Grown s (putCtx σ G') := h

/-- A live node stays one with other variables open. -/
theorem live_put {h : Handle} (hl : LiveE σ.store h) (G' : List Handle) : LiveE (putCtx σ G').store h := hl

theorem decodeL_put (h : Handle) (G' : List Handle) : (putCtx σ G').store.decodeL h = σ.store.decodeL h := ConLecheX86.Link.decodeL_withCtx ..

end Under

end ConLecheX86.F2.Prove.F7.Infer.Guard
