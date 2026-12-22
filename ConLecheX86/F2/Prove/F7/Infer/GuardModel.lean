import ConLecheX86.M3b.Infer
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Guard

open ConLeche ConLecheX86.Model

/-! ## The monad's two run laws on `RM` (state and error) -/

theorem run_bind_ok {α β : Type} {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α}
    (h : m σ = .ok (v, σ₁)) : (m >>= f) σ = f v σ₁ := by
  show (do let r ← m σ; match r with | (a, s) => f a s) = f v σ₁
  rw [h]; rfl

theorem run_bind_congr {α β : Type} {m m' : RM α} {f : α → RM β} {σ : RState} (e : m σ = m' σ) :
    (m >>= f) σ = (m' >>= f) σ := by
  show (do let r ← m σ; match r with | (a, s) => f a s) = (do let r ← m' σ; match r with | (a, s) => f a s)
  rw [e]

/-! ## The reads the model makes without a call of the text -/

/-- `findC` reads the view at the state's store and changes nothing. -/
theorem findC_run (fe : EnvV) (n : H) (σ : RState) : findC fe n σ = .ok (fe.findV σ.store n, σ) := rfl

/-- `levelOf` of a level handle that decodes. -/
theorem levelOf_run {h : H} {σ : RState} {u : ConLeche.Level} (hd : σ.store.decodeL h = some u) :
    levelOf h σ = .ok (u, σ) := by
  show ((match σ.store.decodeL h with | some u => pure u | none => throw Stop.exhausted : RM Level)) σ = _
  rw [hd]; rfl

/-- `viewE` of a live node. -/
theorem viewE_run {h : H} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := by
  show ((match σ.store.viewE? h with | some v => pure v | none => throw Stop.exhausted : RM NodeE)) σ = _
  rw [hv]; rfl

/-- M3a's `view` of a live node. -/
theorem view_run {h : H} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.view h σ = .ok (v, σ) := by
  delta Red.view Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hv, pure, StateT.pure, Except.pure,
    Except.bind]

/-- The level of a sort node, `none` for any other node. -/
def sortOf : NodeE → Option H
  | .sort s => some s
  | _ => none

/-- `formerResSortH`: the pi result `r` read, then its node. -/
theorem formerRes_run {ty r : H} {σ : RState} {v : NodeE} (hr : Red.piResultS σ.store ty = some r)
    (hv : σ.store.viewE? r = some v) :
    formerResSortH ty σ = .ok (sortOf v, σ) := by
  show (do
    let r ← Red.readS (Red.piResultS · ty)
    match ← Red.view r with
    | .sort s => pure (some s)
    | _ => pure none) σ = _
  have h1 : Red.readS (Red.piResultS · ty) σ = .ok (r, σ) := by
    delta Red.readS
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hr, pure, StateT.pure, Except.pure,
      Except.bind]
  rw [run_bind_ok h1, run_bind_ok (view_run hv)]
  cases v <;> rfl

/-! ## The guard, cut by the text's calls -/

/-- What follows `projGuardSortH` in `checkProjGuardH`. -/
noncomputable def afterSort (k : KnotH) (fe : EnvV) (en : ProjEntryH) (us : H) (b? : Option ConLeche.Level) : RM Unit :=
  match b? with
  | none => pure ()
  | some gs => checkProjRowsHF2 k fe en us gs

/-- **The structure's record found** (`findC` of the structure name, an IND record): the sort part, then the rows.
-/
theorem guard_found {k : KnotH} {fe : EnvV} {en : ProjEntryH} {us : H} {σ : RState} {cvT : CValH}
    {caps : IndCapsH} (h : fe.findV σ.store en.structName = some (.indInfo cvT caps)) :
    checkProjGuardHF2 k fe en us σ = (projGuardSortHF2 k cvT caps us >>= afterSort k fe en us) σ := by
  show (do
    match ← findC fe en.structName with
    | some (.indInfo cvT caps) => do
      let b? ← projGuardSortHF2 k cvT caps us
      match b? with
      | none => pure ()
      | some guardSort => checkProjRowsHF2 k fe en us guardSort
    | _ => failE (.invalid "projection from a propositional structure must be a proposition")) σ = _
  rw [run_bind_ok (findC_run fe en.structName σ), h]
  rfl

/-- **The sort part on a stored type whose pi result is a sort `s`** (the text's `infer_guard__gresend` sort
branch): the always-zero test, no step. -/
theorem sortPart_sort {k : KnotH} {cvT : CValH} {caps : IndCapsH} {us r s : H} {σ : RState}
    {sL : ConLeche.Level} (hr : Red.piResultS σ.store cvT.type = some r) (hv : σ.store.viewE? r = some (.sort s))
    (hd : σ.store.decodeL s = some sL) :
    projGuardSortHF2 k cvT caps us σ = .ok ((if sL.isAlwaysZero then some Level.zero else none), σ) := by
  show (do
    match ← formerResSortH cvT.type with
    | some s => do
      let sL ← levelOf s
      pure (if sL.isAlwaysZero then some Level.zero else none)
    | none => do
      let ty ← instLevelParamsHF2 cvT.lps us cvT.type
      let o ← formerSortLoopHF2 k 0 (caps.nparams + caps.nIdx) ty
      match o with
      | some s => do
        let sL ← levelOf s
        pure (if (Level.zeronessOf sL).isNever then none else some sL)
      | none => failE (.invalid "projection from a structure whose type reaches no sort")) σ = _
  rw [run_bind_ok (formerRes_run hr hv)]
  show (levelOf s >>= fun sL => pure (if sL.isAlwaysZero then some Level.zero else none)) σ = _
  rw [run_bind_ok (levelOf_run hd)]
  rfl

/-- What follows the level instantiation of the structure's type in `projGuardSortH` (the text's
`former_sort_loop` call and the never test). -/
noncomputable def formerPart (k : KnotH) (caps : IndCapsH) (ty : H) : RM (Option ConLeche.Level) := do
  let o ← formerSortLoopHF2 k 0 (caps.nparams + caps.nIdx) ty
  match o with
  | some s => do
    let sL ← levelOf s
    pure (if (Level.zeronessOf sL).isNever then none else some sL)
  | none => failE (.invalid "projection from a structure whose type reaches no sort")

/-- **The sort part on a stored type whose pi result is not a sort** (`infer_guard__gformer`). -/
theorem sortPart_former {k : KnotH} {cvT : CValH} {caps : IndCapsH} {us r : H} {σ : RState} {v : NodeE}
    (hr : Red.piResultS σ.store cvT.type = some r) (hv : σ.store.viewE? r = some v)
    (hns : ∀ s, v ≠ .sort s) :
    projGuardSortHF2 k cvT caps us σ = (instLevelParamsHF2 cvT.lps us cvT.type >>= formerPart k caps) σ := by
  show (do
    match ← formerResSortH cvT.type with
    | some s => do
      let sL ← levelOf s
      pure (if sL.isAlwaysZero then some Level.zero else none)
    | none => do
      let ty ← instLevelParamsHF2 cvT.lps us cvT.type
      let o ← formerSortLoopHF2 k 0 (caps.nparams + caps.nIdx) ty
      match o with
      | some s => do
        let sL ← levelOf s
        pure (if (Level.zeronessOf sL).isNever then none else some sL)
      | none => failE (.invalid "projection from a structure whose type reaches no sort")) σ = _
  rw [run_bind_ok (formerRes_run hr hv)]
  have : sortOf v = none := by
    cases v with
    | sort s => exact absurd rfl (hns s)
    | _ => rfl
  rw [this]
  rfl

/-- `former_sort_loop`'s answer `some o` with `o` decoding to `oL`: never → `none`, else `some oL`. -/
theorem formerPart_some {k : KnotH} {caps : IndCapsH} {ty o : H} {σ σ₁ : RState} {oL : ConLeche.Level}
    (hf : formerSortLoopHF2 k 0 (caps.nparams + caps.nIdx) ty σ = .ok (some o, σ₁))
    (hd : σ₁.store.decodeL o = some oL) :
    formerPart k caps ty σ = .ok ((if (Level.zeronessOf oL).isNever then none else some oL), σ₁) := by
  show (formerSortLoopHF2 k 0 (caps.nparams + caps.nIdx) ty >>= fun o => match o with
    | some s => do
      let sL ← levelOf s
      pure (if (Level.zeronessOf sL).isNever then none else some sL)
    | none => failE (.invalid "projection from a structure whose type reaches no sort")) σ = _
  rw [run_bind_ok hf]
  show (levelOf o >>= fun sL => pure (if (Level.zeronessOf sL).isNever then none else some sL)) σ₁ = _
  rw [run_bind_ok (levelOf_run hd)]
  rfl

/-- What follows the constructor's level-instantiated type in `checkProjRowsH`. -/
noncomputable def rowsTail (k : KnotH) (en : ProjEntryH) (gs : ConLeche.Level) (cty : H) : RM Unit := do
  match ← projGuardRowsHF2 en.numParams en.idx cty with
  | some rows => checkGuardRowsH k gs rows
  | none => failE (.invalid "projection from a propositional structure must be a proposition")

/-- **The rows part with the constructor found** (`infer_guard__grows`: `env_find`, then `inst_lparams` of the
constructor's record: `constTyOfH`'s lookup is the same read). -/
theorem rowsPart_found {k : KnotH} {fe : EnvV} {en : ProjEntryH} {us : H} {gs : ConLeche.Level} {σ : RState}
    {ci : CInfoH} (h : fe.findV σ.store en.ctor = some ci) :
    checkProjRowsHF2 k fe en us gs σ = (instLevelParamsHF2 ci.cv.lps us ci.cv.type >>= rowsTail k en gs) σ := by
  show (do
    match ← findC fe en.ctor with
    | some _ => do
      let cty ← constTyOfHF2 fe en.ctor us
      match ← projGuardRowsHF2 en.numParams en.idx cty with
      | some rows => checkGuardRowsH k gs rows
      | none => failE (.invalid "projection from a propositional structure must be a proposition")
    | none => failE (.invalid "projection from a propositional structure must be a proposition")) σ = _
  rw [run_bind_ok (findC_run fe en.ctor σ), h]
  show (constTyOfHF2 fe en.ctor us >>= rowsTail k en gs) σ = _
  refine run_bind_congr ?_
  show (findC fe en.ctor >>= fun o => match o with
    | some ci => instLevelParamsHF2 ci.cv.lps us ci.cv.type
    | none => failE (.internal "constTyAtM: unknown constant")) σ = _
  rw [run_bind_ok (findC_run fe en.ctor σ), h]

/-! ## The parameter loop (`infer_guard__gopen`) -/

/-- The rows of `projGuardRowsH` after its parameters are opened (`acc` innermost first, `r` the raw residual). -/
noncomputable def afterOpen (nP idx : Nat) (acc : List H) (r : H) : RM (Option (List (Nat × H))) := do
  match ← projGuardFastH idx 0 r with
  | some dom =>
    let t ← instListHF2 dom acc idx
    pure (some [(nP + idx, t)])
  | none =>
    let r' ← instListHF2 r acc
    projGuardRowsGoHF2 idx nP r'

/-- `openPisRawGoH` with a continuation on its `acc` and residual. -/
noncomputable def openK (C : List H → H → RM (Option (List (Nat × H)))) (acc : List H) (n : Nat) (e : H) (i : Nat) :
    RM (Option (List (Nat × H))) := do
  match ← openPisRawGoHF2 acc n e i with
  | some (_, acc', r) => C acc' r
  | none => pure none

/-- `projGuardRowsH` is the parameter loop from nothing opened. -/
theorem rows_open (nP idx : Nat) (cty : H) :
    projGuardRowsHF2 nP idx cty = openK (afterOpen nP idx) [] nP cty 0 := rfl

/-- The loop's end: every parameter opened. -/
theorem openK_zero (C : List H → H → RM (Option (List (Nat × H)))) (acc : List H) (e : H) (i : Nat) :
    openK C acc 0 e i = C acc e := by
  show ((pure (some (([] : List H), acc, e)) : RM (Option (List H × List H × H))) >>= fun o => match o with
    | some (_, acc', r) => C acc' r
    | none => pure none) = C acc e
  rfl

/-- `openPisRawGoH`'s binder step, by `rfl` (this module's own lemma, no generated equation). -/
theorem openGo_succ (acc : List H) (n : Nat) (e : H) (i : Nat) :
    openPisRawGoHF2 acc (n + 1) e i = (viewE e >>= fun v => match v with
      | .forallE dom body => instListHF2 dom acc >>= fun t => mkEF2 (.fvar i t) >>= fun fv =>
          openPisRawGoHF2 (fv :: acc) n body (i + 1) >>= fun o => match o with
            | some (fvs, acc', r) => pure (some (fv :: fvs, acc', r))
            | none => pure none
      | _ => pure none) := rfl

theorem openK_pi {C : List H → H → RM (Option (List (Nat × H)))} {acc : List H} {n : Nat} {e dom body : H}
    {i : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.forallE dom body)) :
    openK C acc (n + 1) e i σ =
      (instListHF2 dom acc >>= fun t => mkEF2 (.fvar i t) >>= fun fv => openK C (fv :: acc) n body (i + 1)) σ := by
  show (openPisRawGoHF2 acc (n + 1) e i >>= fun o => match o with
    | some (_, acc', r) => C acc' r
    | none => pure none) σ = _
  rw [openGo_succ, bind_assoc, run_bind_ok (viewE_run hv)]
  refine congrFun ?_ σ
  dsimp only
  simp only [bind_assoc]
  refine congrArg (instListHF2 dom acc >>= ·) (funext fun t => ?_)
  refine congrArg (mkEF2 (.fvar i t) >>= ·) (funext fun fv => ?_)
  show _ = (openPisRawGoHF2 (fv :: acc) n body (i + 1) >>= fun o => match o with
    | some (_, acc', r) => C acc' r
    | none => pure none)
  refine congrArg (openPisRawGoHF2 (fv :: acc) n body (i + 1) >>= ·) (funext fun o => ?_)
  rcases o with _ | ⟨fvs, acc', r⟩ <;> simp only [pure_bind]

/-! ## The read-only tests -/

/-- `hasLooseBVarInH d w e` from the reader's answer (`has_loose_bvar_in`'s model). -/
theorem hlbi_run {d w : Nat} {e : H} {σ : RState} {b : Bool}
    (hb : (if w = 0 then some false else looseBVarInS σ.store w e d) = some b) :
    hasLooseBVarInH d w e σ = .ok (b, σ) := by
  by_cases hw : w = 0
  · subst hw
    simp only [ite_true, Option.some.injEq] at hb
    subst hb
    rfl
  · simp only [hw, ite_false] at hb
    show (if w = 0 then pure false else Red.readS (looseBVarInS · w e d) : RM Bool) σ = _
    rw [if_neg hw]
    delta Red.readS
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, pure, StateT.pure, Except.pure,
      Except.bind]

/-- `hasLooseBVarBH i e` from the reader's answer (`has_loose_bvar`'s model). -/
theorem hlb_run {i : Nat} {e : H} {σ : RState} {b : Bool} (hb : looseBVarBS σ.store e i = some b) :
    hasLooseBVarBH i e σ = .ok (b, σ) := by
  show Red.readS (looseBVarBS · e i) σ = _
  delta Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, pure, StateT.pure, Except.pure,
    Except.bind]

/-! ## The fast case (`infer_guard__gfast`, `infer_guard__gfastlast`) -/

/-- The slow case's start (`infer_guard__gslow`): the residual substituted, then the field loop. -/
noncomputable def slowK (nP idx : Nat) (acc : List H) (r : H) : RM (Option (List (Nat × H))) := do
  let r' ← instListHF2 r acc
  projGuardRowsGoHF2 idx nP r'

/-- `projGuardFastH k j e` with `afterOpen`'s continuation (`r` the raw residual it started from). -/
noncomputable def fastK (nP idx : Nat) (acc : List H) (r : H) (k j : Nat) (e : H) : RM (Option (List (Nat × H))) := do
  match ← projGuardFastH k j e with
  | some dom =>
    let t ← instListHF2 dom acc idx
    pure (some [(nP + idx, t)])
  | none => slowK nP idx acc r

theorem afterOpen_fast (nP idx : Nat) (acc : List H) (r : H) :
    afterOpen nP idx acc r = fastK nP idx acc r idx 0 r := rfl

theorem fastGo_zero (j : Nat) (e : H) : projGuardFastH 0 j e = (viewE e >>= fun v => match v with
    | .forallE dom _ => hasLooseBVarInH 0 j e >>= fun b => if b then pure none else pure (some dom)
    | _ => pure none) := rfl

theorem fastGo_succ (k j : Nat) (e : H) : projGuardFastH (k + 1) j e = (viewE e >>= fun v => match v with
    | .forallE dom body => hasLooseBVarInH 0 j dom >>= fun b =>
        if b then pure none else projGuardFastH k (j + 1) body
    | _ => pure none) := rfl

/-- Not a binder: the slow case. -/
theorem fastK_notpi {nP idx : Nat} {acc : List H} {r : H} {k j : Nat} {e : H} {σ : RState} {v : NodeE}
    (hv : σ.store.viewE? e = some v) (hnp : ∀ a b, v ≠ .forallE a b) :
    fastK nP idx acc r k j e σ = slowK nP idx acc r σ := by
  show (projGuardFastH k j e >>= _) σ = _
  have h0 : projGuardFastH k j e σ = .ok (none, σ) := by
    rcases k with _ | k
    · rw [fastGo_zero, run_bind_ok (viewE_run hv)]
      cases v with
      | forallE a b => exact absurd rfl (hnp a b)
      | _ => rfl
    · rw [fastGo_succ, run_bind_ok (viewE_run hv)]
      cases v with
      | forallE a b => exact absurd rfl (hnp a b)
      | _ => rfl
  rw [run_bind_ok h0]

/-- A field before the projected one whose type mentions an earlier field (or the window test says so): the slow
case. -/
theorem fastK_succ_true {nP idx : Nat} {acc : List H} {r : H} {k j : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j dom σ = .ok (true, σ)) :
    fastK nP idx acc r (k + 1) j e σ = slowK nP idx acc r σ := by
  show (projGuardFastH (k + 1) j e >>= _) σ = _
  have h0 : projGuardFastH (k + 1) j e σ = .ok (none, σ) := by
    rw [fastGo_succ, run_bind_ok (viewE_run hv)]
    exact run_bind_ok hb
  rw [run_bind_ok h0]

/-- A field before the projected one that passes: the next field. -/
theorem fastK_succ_false {nP idx : Nat} {acc : List H} {r : H} {k j : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j dom σ = .ok (false, σ)) :
    fastK nP idx acc r (k + 1) j e σ = fastK nP idx acc r k (j + 1) body σ := by
  show (projGuardFastH (k + 1) j e >>= _) σ = (projGuardFastH k (j + 1) body >>= _) σ
  refine run_bind_congr ?_
  rw [fastGo_succ, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-- The projected field, its window test true: the slow case. -/
theorem fastK_zero_true {nP idx : Nat} {acc : List H} {r : H} {j : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j e σ = .ok (true, σ)) :
    fastK nP idx acc r 0 j e σ = slowK nP idx acc r σ := by
  show (projGuardFastH 0 j e >>= _) σ = _
  have h0 : projGuardFastH 0 j e σ = .ok (none, σ) := by
    rw [fastGo_zero, run_bind_ok (viewE_run hv)]
    exact run_bind_ok hb
  rw [run_bind_ok h0]

/-- The projected field, its window test false: ONE row, the field's domain with the parameters substituted. -/
theorem fastK_zero_false {nP idx : Nat} {acc : List H} {r : H} {j : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarInH 0 j e σ = .ok (false, σ)) :
    fastK nP idx acc r 0 j e σ =
      (instListHF2 dom acc idx >>= fun t => pure (some [(nP + idx, t)])) σ := by
  show (projGuardFastH 0 j e >>= _) σ = _
  have h0 : projGuardFastH 0 j e σ = .ok (some dom, σ) := by
    rw [fastGo_zero, run_bind_ok (viewE_run hv)]
    exact run_bind_ok hb
  rw [run_bind_ok h0]

noncomputable def goK (pre : List (Nat × H)) (k d : Nat) (e : H) : RM (Option (List (Nat × H))) := do
  match ← projGuardRowsGoHF2 k d e with
  | some rows => pure (some (pre ++ rows))
  | none => pure none

theorem slowK_go (nP idx : Nat) (acc : List H) (r : H) :
    slowK nP idx acc r = (instListHF2 r acc >>= goK [] idx nP) := by
  show (instListHF2 r acc >>= fun r' => projGuardRowsGoHF2 idx nP r') = _
  refine congrArg (instListHF2 r acc >>= ·) (funext fun r' => ?_)
  show _ = (projGuardRowsGoHF2 idx nP r' >>= fun o => match o with
    | some rows => pure (some ([] ++ rows))
    | none => pure none)
  conv => lhs; rw [← bind_pure (projGuardRowsGoHF2 idx nP r')]
  refine congrArg (projGuardRowsGoHF2 idx nP r' >>= ·) (funext fun o => ?_)
  rcases o with _ | rows <;> rfl

theorem goGo_zero (d : Nat) (e : H) : projGuardRowsGoHF2 0 d e = (viewE e >>= fun v => match v with
    | .forallE dom _ => pure (some [(d, dom)])
    | _ => pure none) := rfl

theorem goGo_succ (k d : Nat) (e : H) : projGuardRowsGoHF2 (k + 1) d e = (viewE e >>= fun v => match v with
    | .forallE dom body => hasLooseBVarBH 0 body >>= fun b =>
        if b then
          mkEF2 (.fvar d dom) >>= fun fv => inst1HF2 body fv >>= fun b' =>
            projGuardRowsGoHF2 k (d + 1) b' >>= fun o => match o with
              | some rows => pure (some ((d, dom) :: rows))
              | none => pure none
        else projGuardRowsGoHF2 k (d + 1) body
    | _ => pure none) := rfl

/-- The projected field: the last row. -/
theorem goK_last {pre : List (Nat × H)} {d : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) :
    goK pre 0 d e σ = .ok (some (pre ++ [(d, dom)]), σ) := by
  show (projGuardRowsGoHF2 0 d e >>= _) σ = _
  have h0 : projGuardRowsGoHF2 0 d e σ = .ok (some [(d, dom)], σ) := by
    rw [goGo_zero, run_bind_ok (viewE_run hv)]
    rfl
  rw [run_bind_ok h0]
  rfl

/-- A field the rest does not use: stepped over. -/
theorem goK_skip {pre : List (Nat × H)} {k d : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarBH 0 body σ = .ok (false, σ)) :
    goK pre (k + 1) d e σ = goK pre k (d + 1) body σ := by
  show (projGuardRowsGoHF2 (k + 1) d e >>= _) σ = (projGuardRowsGoHF2 k (d + 1) body >>= _) σ
  refine run_bind_congr ?_
  rw [goGo_succ, run_bind_ok (viewE_run hv)]
  exact run_bind_ok hb

/-- A field the rest uses: a row, then opened at its free variable. -/
theorem goK_row {pre : List (Nat × H)} {k d : Nat} {e dom body : H} {σ : RState}
    (hv : σ.store.viewE? e = some (.forallE dom body)) (hb : hasLooseBVarBH 0 body σ = .ok (true, σ)) :
    goK pre (k + 1) d e σ =
      (mkEF2 (.fvar d dom) >>= fun fv => inst1HF2 body fv >>= fun b' => goK (pre ++ [(d, dom)]) k (d + 1) b') σ := by
  show (projGuardRowsGoHF2 (k + 1) d e >>= _) σ = _
  rw [goGo_succ, bind_assoc, run_bind_ok (viewE_run hv)]
  dsimp only
  rw [bind_assoc, run_bind_ok hb]
  try dsimp only
  rw [if_pos rfl]
  refine congrFun ?_ σ
  simp only [bind_assoc]
  refine congrArg (mkEF2 (.fvar d dom) >>= ·) (funext fun fv => ?_)
  refine congrArg (inst1HF2 body fv >>= ·) (funext fun b' => ?_)
  show _ = (projGuardRowsGoHF2 k (d + 1) b' >>= fun o => match o with
    | some rows => pure (some (pre ++ [(d, dom)] ++ rows))
    | none => pure none)
  refine congrArg (projGuardRowsGoHF2 k (d + 1) b' >>= ·) (funext fun o => ?_)
  rcases o with _ | rows
  · rfl
  · simp only [pure_bind, List.append_assoc, List.singleton_append]

/-! ## The rows' check (`infer_guard__gcloop`) -/

theorem checkRows_nil (k : KnotH) (gs : Level) : checkGuardRowsH k gs [] = pure () := rfl

/-- One row passes: its domain's io type `t`, its normal form `w` a sort `u` decoding to `uL`, `zeroWhereZero` true.
-/
theorem checkRows_pass {k : KnotH} {gs : Level} {d : Nat} {dom t w u : H} {rest : List (Nat × H)}
    {σ σ₁ σ₂ : RState} {uL : Level} (hi : k.inferIO d dom σ = .ok (t, σ₁)) (hw : k.whnf d t σ₁ = .ok (w, σ₂))
    (hv : σ₂.store.viewE? w = some (.sort u)) (hd : σ₂.store.decodeL u = some uL)
    (hz : Level.zeroWhereZero gs uL = true) :
    checkGuardRowsH k gs ((d, dom) :: rest) σ = checkGuardRowsH k gs rest σ₂ := by
  show (do
      let t ← k.inferIO d dom
      let w ← k.whnf d t
      match ← viewE w with
      | .sort u => do
        let uL ← levelOf u
        unless Level.zeroWhereZero gs uL do
          failE (.invalid "projection from a propositional structure must be a proposition")
        checkGuardRowsH k gs rest
      | _ => failE (.invalid "expected a sort")) σ = _
  rw [run_bind_ok hi, run_bind_ok hw, run_bind_ok (viewE_run hv)]
  dsimp only
  rw [run_bind_ok (levelOf_run hd)]
  simp only [hz, ↓reduceIte]

end ConLecheX86.F2.Prove.F7.Infer.Guard
