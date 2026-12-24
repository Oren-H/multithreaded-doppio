import ConLecheX86.M3a.WhnfCore
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Hand.F2.Model2.CopyR

open ConLeche

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 coreAgainHF2 wmProjHF2 wmPm WmFns)

/-- What the loop's model is given beside the knot: the kept tables' limits and the machine's callees. -/
structure WcL where
  lim : Lim2
  C : EnvV → Bool → KnotH → WmFns
  /-- how many counted steps are left at the loop's head (`whnfCoreLoopW`'s `r`; the full mode does not read it) -/
  r : Nat := 4

instance : Coe WcL Lim2 := ⟨WcL.lim⟩

/-- The same with `r` steps left. -/
def WcL.at (L : WcL) (r : Nat) : WcL := { L with r := r }

/-- The loop's equation with a unit left. -/
theorem loopW_succ (L : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (cheap : Bool) (r : Nat) (pend : List Handle) (e : Handle)
    (n : Nat) : whnfCoreLoopWF2 L C fe eager k d cheap (n + 1) r pend e = (do
    let v ← Red.view e
    if easyN v then
      storeChainFHF2 L fe eager cheap pend [] e
      pure e
    else
      let h ← Red.appFn e
      let hv ← Red.view h
      let key := keyN hv v
      match ← (if key && !cheap then whnfCoreLookupH fe eager false e else pure none) with
      | some r =>
        storeChainFHF2 L fe eager cheap pend [] r
        pure r
      | none =>
        match ← whnfCoreStepWF2 L C fe eager k d cheap h e with
        | .done r =>
          let st := !cheap && storesDone key v e r
          storeChainFHF2 L fe eager cheap (pushKey st e pend) [] r
          pure r
        | .cont e' =>
          let st := !cheap && key
          if cheap && key then
            if r = 1 then
              match ← coreAgainHF2 L C fe eager k d e' with
              | some a => pure a
              | none => whnfCoreLoopWF2 L C fe eager k d cheap n 4 (pushKey st e pend) e'
            else whnfCoreLoopWF2 L C fe eager k d cheap n (r - 1) (pushKey st e pend) e'
          else whnfCoreLoopWF2 L C fe eager k d cheap n r (pushKey st e pend) e') := rfl

section
variable (L : WcL) (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat)

/-- **How the loop goes on with `e'` behind a counted step**: the full mode as it is; the cheap one with a step less, or, behind the last one, with the head machine's answer. -/
noncomputable def nextL (c : Bool) (m : Nat) (P : List Handle) (e' : Handle) : RM Handle :=
  if c = true then
    if L.r = 1 then coreAgainHF2 L.lim L.C fe e k d e' >>= fun o => match o with
      | some a => pure a
      | none => whnfCoreLoopWF2 L.lim L.C fe e k d c m 4 P e'
    else whnfCoreLoopWF2 L.lim L.C fe e k d c m (L.r - 1) P e'
  else whnfCoreLoopWF2 L.lim L.C fe e k d c m L.r P e'

/-- **What the loop does with a step's answer** when the term had a key (`key = true`: a not-stuck application,
`proj`, `letE`); `vapp`: the term is an application (then `storesDone` also asks `r ≠ cur`). -/
noncomputable def contK (c : Bool) (m : Nat) (P : List Handle) (cur : Handle) (vapp : Bool) : WhnfStepH → RM Handle
  | .done r => do
    storeChainFHF2 L fe e c (pushKey (!c && (if vapp then !(r == cur) else true)) cur P) [] r
    pure r
  | .cont e' => nextL L fe e k d c m (pushKey (!c) cur P) e'

/-- **`whnfCore`'s body**: the loop from its start; how many counted steps are left is read off the term's kind (`coreTurns`). -/
noncomputable def startL (c : Bool) (i : Handle) : RM Handle :=
  Red.view i >>= fun v => whnfCoreLoopWF2 L.lim L.C fe e k d c whnfCoreLoopFuel (ConLecheX86.Link.Head.coreTurns v) [] i

/-- The finish: the chain's stores, then the answer. -/
noncomputable def finH (c : Bool) (P : List Handle) (r : Handle) : RM Handle := do
  storeChainFHF2 L fe e c P [] r
  pure r

end

end ConLecheX86.F2.Prove.F7.WhnfCore

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 coreAgainHF2 wmProjHF2 wmPm WmFns)

section Loop
variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}
  {σ : RState}

theorem step_ns {f a h : Handle} {hv : NodeE} (hv1 : σ.store.viewE? cur = some (.app f a))
    (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = false) :
    whnfCoreStepWF2 L.lim L.C fe e k d c h cur σ =
      (do let args ← Red.appArgsArr cur; let v ← k.whnfCore c d h; whnfAppHF2 fe e k d cur v args 0) σ := by
  rw [whnfCoreStepWF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only []
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.isStuckHead_run hv2), hs]
  rfl

/-- An easy kind: the chain's stores and the term itself. -/
theorem loop_easy {v : NodeE} (hv : σ.store.viewE? cur = some v) (he : easyN v = true) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ = finH L fe e c P cur σ := by
  simp [loopW_succ, finH, ConLecheX86.Prove.F7.WhnfCore.view_run hv, he, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- A stuck application (its head is its own head normal form, not a λ): no key, the stuck arm. -/
theorem loop_stuck {f a h : Handle} {hv : NodeE} (hv1 : σ.store.viewE? cur = some (.app f a))
    (ha : Red.appFnS σ.store cur = some h) (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = true) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ =
      (do
        match ← whnfStuckHF2 fe e k d h cur with
        | .done r => finH L fe e c P r
        | .cont e' => whnfCoreLoopWF2 L.lim L.C fe e k d c m L.r P e') σ := by
  rw [loopW_succ, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only [easyN, Bool.false_eq_true, ↓reduceIte]
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appFn_run ha), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv2)]
  simp only [keyN, hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hstep : whnfCoreStepWF2 L.lim L.C fe e k d c h cur σ = whnfStuckHF2 fe e k d h cur σ := by
    rw [whnfCoreStepWF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
    simp only []
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.isStuckHead_run hv2), hs]
    rfl
  refine ConLecheX86.Prove.F7.WhnfCore.bind_congr_run hstep ?_
  intro st
  cases st <;> simp [storesDone, pushKey, finH]

/-- A not-stuck application: the key's lookup (full mode), the head's `whnfCore`, `whnfAppH` from 0. -/
theorem loop_ns {f a h : Handle} {hv : NodeE} (hv1 : σ.store.viewE? cur = some (.app f a))
    (ha : Red.appFnS σ.store cur = some h) (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = false) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ =
      (do
        match ← (if !c then probeU fe e .whnfCore cur else pure none) with
        | some r => finH L fe e c P r
        | none => do
          let args ← Red.appArgsArr cur
          let v ← k.whnfCore c d h
          let st ← whnfAppHF2 fe e k d cur v args 0
          contK L fe e k d c m P cur true st) σ := by
  rw [loopW_succ, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only [easyN, Bool.false_eq_true, ↓reduceIte]
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appFn_run ha), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv2)]
  simp only [keyN, hs, Bool.not_false, Bool.true_and]
  have hnone : ∀ σ' : RState, σ'.store = σ.store →
      ((whnfCoreStepWF2 L.lim L.C fe e k d c h cur >>= fun st => match st with
        | WhnfStepH.done r => do
          storeChainFHF2 L fe e c (pushKey (!c && storesDone true (NodeE.app f a) cur r) cur P) [] r
          pure r
        | WhnfStepH.cont e' =>
          if (c && true) = true then
            if L.r = 1 then
              coreAgainHF2 L.lim L.C fe e k d e' >>= fun o => match o with
                | some a => pure a
                | none => whnfCoreLoopWF2 L.lim L.C fe e k d c m 4 (pushKey (!c && true) cur P) e'
            else whnfCoreLoopWF2 L.lim L.C fe e k d c m (L.r - 1) (pushKey (!c && true) cur P) e'
          else whnfCoreLoopWF2 L.lim L.C fe e k d c m L.r (pushKey (!c && true) cur P) e') σ' =
      (do
          let args ← Red.appArgsArr cur
          let v ← k.whnfCore c d h
          let st ← whnfAppHF2 fe e k d cur v args 0
          contK L fe e k d c m P cur true st) σ') := by
    intro σ' hσ
    have hv1' : σ'.store.viewE? cur = some (.app f a) := hσ ▸ hv1
    have hv2' : σ'.store.viewE? h = some hv := hσ ▸ hv2
    rw [show ((Red.appArgsArr cur >>= fun args => k.whnfCore c d h >>= fun v => whnfAppHF2 fe e k d cur v args 0 >>=
          fun st => contK L fe e k d c m P cur true st) : RM Handle) =
        ((Red.appArgsArr cur >>= fun args => k.whnfCore c d h >>= fun v => whnfAppHF2 fe e k d cur v args 0) >>=
          contK L fe e k d c m P cur true) from by simp only [bind_assoc]]
    refine ConLecheX86.Prove.F7.WhnfCore.bind_congr_run (step_ns hv1' hv2' hs) ?_
    intro st
    cases st <;> simp [storesDone, pushKey, contK, nextL]
  cases c
  · simp only [Bool.not_false, ↓reduceIte, whnfCoreLookupH, Bool.false_eq_true]
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.probeU_run, ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.probeU_run]
    split
    · simp [finH]
    · split
      · cases hq : σ.getL ((Slot.whnfCore).sid e) cur with
        | some r => first | rfl | simp [finH]
        | none => exact hnone σ rfl
      · exact hnone σ rfl
  · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [pure_bind, pure_bind]
    exact hnone σ rfl

/-- `proj sn i pe`: the key's lookup; in the full mode the one-delta lazy projection (`projLazyHF2`), whose field
continues the loop; then the scrutinee (cheap: `whnfCore true`; full: `whnf`), `reduceProjCoreHF2`. -/
theorem loop_proj {sn pe : Handle} {i : Nat} (hv1 : σ.store.viewE? cur = some (.proj sn i pe)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ =
      (do
        match ← (if !c then probeU fe e .whnfCore cur else pure none) with
        | some r => finH L fe e c P r
        | none => do
          match ← (if c then pure none else wmProjHF2 L.lim (wmPm L.C fe e k d) pe sn i) with
          | some f => contK L fe e k d c m P cur false (.cont f)
          | none => do
            let cc ← (if c then k.whnfCore true d pe else k.whnf d pe)
            match ← reduceProjCoreHF2 fe sn i cc with
            | some m' => contK L fe e k d c m P cur false (.cont m')
            | none => contK L fe e k d c m P cur false (.done cur)) σ := by
  rw [loopW_succ, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only [easyN, Bool.false_eq_true, ↓reduceIte]
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appFn_run (ConLecheX86.Prove.F7.WhnfCore.appFnS_self hv1 (by simp))), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only [keyN, Bool.true_and]
  have hnone : ∀ σ' : RState, σ'.store = σ.store →
      ((whnfCoreStepWF2 L.lim L.C fe e k d c cur cur >>= fun st => match st with
        | WhnfStepH.done r => do
          storeChainFHF2 L fe e c (pushKey (!c && storesDone true (NodeE.proj sn i pe) cur r) cur P) [] r
          pure r
        | WhnfStepH.cont e' =>
          if (c && true) = true then
            if L.r = 1 then
              coreAgainHF2 L.lim L.C fe e k d e' >>= fun o => match o with
                | some a => pure a
                | none => whnfCoreLoopWF2 L.lim L.C fe e k d c m 4 (pushKey (!c && true) cur P) e'
            else whnfCoreLoopWF2 L.lim L.C fe e k d c m (L.r - 1) (pushKey (!c && true) cur P) e'
          else whnfCoreLoopWF2 L.lim L.C fe e k d c m L.r (pushKey (!c && true) cur P) e') σ' =
      ((if c then pure none else wmProjHF2 L.lim (wmPm L.C fe e k d) pe sn i) >>= fun o => match o with
        | some f => contK L fe e k d c m P cur false (.cont f)
        | none =>
          (if c then k.whnfCore true d pe else k.whnf d pe) >>= fun cc =>
            reduceProjCoreHF2 fe sn i cc >>= fun r => match r with
            | some m' => contK L fe e k d c m P cur false (.cont m')
            | none => contK L fe e k d c m P cur false (.done cur)) σ') := by
    intro σ' hσ
    have hv1' : σ'.store.viewE? cur = some (.proj sn i pe) := hσ ▸ hv1
    have hstep : whnfCoreStepWF2 L.lim L.C fe e k d c cur cur σ' =
        ((if c then pure none else wmProjHF2 L.lim (wmPm L.C fe e k d) pe sn i) >>= fun o => match o with
          | some f => pure (WhnfStepH.cont f)
          | none =>
            (if c then k.whnfCore true d pe else k.whnf d pe) >>= fun cc =>
              reduceProjCoreHF2 fe sn i cc >>= fun r => match r with
              | some m' => pure (WhnfStepH.cont m')
              | none => pure (WhnfStepH.done cur)) σ' := by
      rw [whnfCoreStepWF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1')]
      cases c <;> rfl
    refine (ConLecheX86.Prove.F7.WhnfCore.bind_congr_run hstep (fun _ => rfl)).trans ?_
    simp only [bind_assoc]
    refine ConLecheX86.Prove.F7.WhnfCore.bind_congr_run rfl (fun o => ?_)
    cases o with
    | some f => simp [storesDone, pushKey, contK, nextL]
    | none =>
      simp only [bind_assoc]
      refine funext fun σ'' => ConLecheX86.Prove.F7.WhnfCore.bind_congr_run rfl (fun cc => ?_)
      refine congrArg (reduceProjCoreHF2 fe sn i cc >>= ·) (funext fun r => ?_)
      cases r <;> simp [storesDone, pushKey, contK, nextL]
  cases c
  · simp only [Bool.not_false, ↓reduceIte, whnfCoreLookupH, Bool.false_eq_true]
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.probeU_run, ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.probeU_run]
    split
    · simp [finH]
    · split
      · cases hq : σ.getL ((Slot.whnfCore).sid e) cur with
        | some r => first | rfl | simp [finH]
        | none => exact hnone σ rfl
      · exact hnone σ rfl
  · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [pure_bind, pure_bind]
    exact hnone σ rfl

/-- `letE t v b`: the key's lookup, `inst1 b v`. -/
theorem loop_let {t v b : Handle} (hv1 : σ.store.viewE? cur = some (.letE t v b)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ =
      (do
        match ← (if !c then probeU fe e .whnfCore cur else pure none) with
        | some r => finH L fe e c P r
        | none => do
          let e' ← asks (Red.inst1F2 b v)
          contK L fe e k d c m P cur false (.cont e')) σ := by
  rw [loopW_succ, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only [easyN, Bool.false_eq_true, ↓reduceIte]
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appFn_run (ConLecheX86.Prove.F7.WhnfCore.appFnS_self hv1 (by simp))), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only [keyN, Bool.true_and]
  have hnone : ∀ σ' : RState, σ'.store = σ.store →
      ((whnfCoreStepWF2 L.lim L.C fe e k d c cur cur >>= fun st => match st with
        | WhnfStepH.done r => do
          storeChainFHF2 L fe e c (pushKey (!c && storesDone true (NodeE.letE t v b) cur r) cur P) [] r
          pure r
        | WhnfStepH.cont e' =>
          if (c && true) = true then
            if L.r = 1 then
              coreAgainHF2 L.lim L.C fe e k d e' >>= fun o => match o with
                | some a => pure a
                | none => whnfCoreLoopWF2 L.lim L.C fe e k d c m 4 (pushKey (!c && true) cur P) e'
            else whnfCoreLoopWF2 L.lim L.C fe e k d c m (L.r - 1) (pushKey (!c && true) cur P) e'
          else whnfCoreLoopWF2 L.lim L.C fe e k d c m L.r (pushKey (!c && true) cur P) e') σ' =
      (asks (Red.inst1F2 b v) >>= fun e' => contK L fe e k d c m P cur false (.cont e')) σ') := by
    intro σ' hσ
    have hv1' : σ'.store.viewE? cur = some (.letE t v b) := hσ ▸ hv1
    have hstep : whnfCoreStepWF2 L.lim L.C fe e k d c cur cur σ' =
        (asks (Red.inst1F2 b v) >>= fun e' => pure (WhnfStepH.cont e')) σ' := by
      rw [whnfCoreStepWF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1')]
    refine (ConLecheX86.Prove.F7.WhnfCore.bind_congr_run hstep (fun _ => rfl)).trans ?_
    simp only [bind_assoc]
    refine ConLecheX86.Prove.F7.WhnfCore.bind_congr_run rfl (fun e' => ?_)
    simp [pushKey, contK, nextL]
  cases c
  · simp only [Bool.not_false, ↓reduceIte, whnfCoreLookupH, Bool.false_eq_true]
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.probeU_run, ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.probeU_run]
    split
    · simp [finH]
    · split
      · cases hq : σ.getL ((Slot.whnfCore).sid e) cur with
        | some r => first | rfl | simp [finH]
        | none => exact hnone σ rfl
      · exact hnone σ rfl
  · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [pure_bind, pure_bind]
    exact hnone σ rfl

/-- The body at a term whose kind is known. -/
theorem start_eq {i : Handle} {v : NodeE} (hv : σ.store.viewE? i = some v) :
    startL L fe e k d c i σ = whnfCoreLoopWF2 (L.at (ConLecheX86.Link.Head.coreTurns v)).lim (L.at (ConLecheX86.Link.Head.coreTurns v)).C fe e k d c whnfCoreLoopFuel
      (L.at (ConLecheX86.Link.Head.coreTurns v)).r [] i σ := by
  unfold startL
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv)]
  rfl

/-- In the full mode the count is not read. -/
theorem loop_full : ∀ (n r r' : Nat) (P : List Handle) (i : Handle),
    whnfCoreLoopWF2 L.lim L.C fe e k d false n r P i = whnfCoreLoopWF2 L.lim L.C fe e k d false n r' P i
  | 0, _, _, _, _ => rfl
  | n + 1, r, r', P, i => by
    rw [loopW_succ, loopW_succ]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [fun P i => loop_full n r r' P i]

/-- The body is the loop with four steps left: in the full mode, and in the cheap one at a term that is no projection. -/
theorem start_at (hr : L.r = 4) {i : Handle} {v : NodeE} (hv : σ.store.viewE? i = some v) (h : c = false ∨ ConLecheX86.Link.Head.coreTurns v = 4) :
    startL L fe e k d c i σ = whnfCoreLoopWF2 L.lim L.C fe e k d c whnfCoreLoopFuel L.r [] i σ := by
  rw [start_eq hv]
  show whnfCoreLoopWF2 L.lim L.C fe e k d c whnfCoreLoopFuel (ConLecheX86.Link.Head.coreTurns v) [] i σ = _
  rcases h with rfl | h
  · rw [loop_full _ _ L.r]
  · rw [h, hr]

/-- The cheap mode behind a projection's own first step: four steps are left. -/
theorem next_first (hr : L.r = 4) {v : NodeE} (h : ConLecheX86.Link.Head.coreTurns v = 5) (m : Nat) (P : List Handle) (i : Handle) :
    nextL (L.at (ConLecheX86.Link.Head.coreTurns v)) fe e k d true m P i = whnfCoreLoopWF2 L.lim L.C fe e k d true m L.r P i := by
  unfold nextL WcL.at
  rw [h, hr]; rfl

end Loop

section More

variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool}

theorem finH_nil (r : Handle) : finH L fe e c [] r = pure r := by
  simp [finH, storeChainFHF2]

theorem finH_cons (p : Handle) (P : List Handle) (r : Handle) :
    finH L fe e false (p :: P) r = (do putUMF2 L fe e .whnfCore p r; finH L fe e false P r) := by
  cases P <;> simp [finH, storeChainFHF2, List.forM_cons]

/-- **The knot's whnfCore of a λ** (the code's inlined call `whnf_core__ns_lam`): the term itself, no state change. -/
theorem core_lam {K : EnvV → Nat → Bool → KnotH}
    (hKC : ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
      startL L fe e (K fe f e) d c i)
    {f : Nat} {h ty b : Handle} {σ : RState} (hv : σ.store.viewE? h = some (.lam ty b)) :
    (K fe (f + 1) e).whnfCore c d h σ = .ok (h, σ) := by
  rw [hKC, start_eq hv, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, loop_easy hv rfl, finH_nil]
  rfl

/-- A λ head normal form starts the β peel. -/
theorem whnfApp_lam {ap : Handle} {v ty body : Handle} {args : Array Handle} {σ : RState}
    (hv : σ.store.viewE? v = some (.lam ty body)) (hs : 0 < args.size) :
    whnfAppHF2 fe e k d ap v args 0 σ = betaPeelHF2 ap body 0 args 1 σ := by
  rw [whnfAppHF2, dite_eq_left hs, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv)]

theorem peel_step {ap : Handle} {t ty body : Handle} {s i : Nat} {args : Array Handle} {σ : RState} (hi : i < args.size)
    (hv : σ.store.viewE? t = some (.lam ty body)) :
    betaPeelHF2 ap t s args i σ = betaPeelHF2 ap body s args (i + 1) σ := by
  rw [betaPeelHF2, dite_eq_left hi, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv)]

theorem peel_stop {ap : Handle} {t : Handle} {s i : Nat} {args : Array Handle} {σ : RState} {tv : NodeE} (hi : i < args.size)
    (hv : σ.store.viewE? t = some tv) (hnl : ∀ ty b, tv ≠ .lam ty b) :
    betaPeelHF2 ap t s args i σ =
      (do let e' ← askBetaHF2 ap t args s i; pure (WhnfStepH.cont (← Red.mkAppRangeF2 e' args i args.size))) σ := by
  rw [betaPeelHF2, dite_eq_left hi, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv)]
  cases tv <;> first | rfl | exact absurd rfl (hnl _ _)

theorem peel_end {ap : Handle} {t : Handle} {s i : Nat} {args : Array Handle} {σ : RState} (hi : i = args.size) :
    betaPeelHF2 ap t s args i σ = (do let e' ← askBetaHF2 ap t args s i; pure (WhnfStepH.cont e')) σ := by
  rw [betaPeelHF2, dite_eq_right (by lia)]

/-- The range walk reads `args` only below `n`: two arrays that agree there give the same walk. -/
theorem go_congr (useMemo : MemoPolicy) {A B : Array Handle} {n : Nat} (hA : n ≤ A.size) (hB : n ≤ B.size)
    (hAB : ∀ x (hx : x < n), A[x]'(by lia) = B[x]'(by lia)) :
    ∀ k h d s, instRevGoF2 useMemo A n k h d s = instRevGoF2 useMemo B n k h d s := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s
  have hent : ∀ c < h, ∀ d s, instRevEnterF2 useMemo A n k c d s = instRevEnterF2 useMemo B n k c d s := by
    intro c hc d s
    rw [instRevEnterF2, instRevEnterF2, ihh c hc]
  unfold instRevGoF2
  rcases hv : s.st.viewE? h with _ | v
  · rfl
  cases v with
  | bvar i =>
    simp only []
    by_cases hj : i - d < k
    · rw [dite_eq_left hj, dite_eq_left hj]
      by_cases hjn : i - d < n
      · rw [dite_eq_left ⟨hjn, hA⟩, dite_eq_left ⟨hjn, hB⟩, hAB (n - 1 - (i - d)) (by lia), ihk (i - d) hj]
      · rw [dite_eq_right (fun h' => hjn h'.1), dite_eq_right (fun h' => hjn h'.1)]
    · rw [dite_eq_right hj, dite_eq_right hj]
  | app f a =>
    simp only []
    by_cases hf : f < h
    · by_cases ha : a < h
      · simp only [hf, ha, dite_true, hent f hf, hent a ha]
      · simp only [hf, ha, dite_true, dite_false]
    · simp only [hf, dite_false]
  | lam ty b =>
    simp only []
    by_cases ht : ty < h
    · by_cases hb : b < h
      · simp only [ht, hb, dite_true, hent ty ht, hent b hb]
      · simp only [ht, hb, dite_true, dite_false]
    · simp only [ht, dite_false]
  | forallE ty b =>
    simp only []
    by_cases ht : ty < h
    · by_cases hb : b < h
      · simp only [ht, hb, dite_true, hent ty ht, hent b hb]
      · simp only [ht, hb, dite_true, dite_false]
    · simp only [ht, dite_false]
  | letE ty x b =>
    simp only []
    by_cases ht : ty < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · simp only [ht, hx, hb, dite_true, hent ty ht, hent x hx, hent b hb]
        · simp only [ht, hx, hb, dite_true, dite_false]
      · simp only [ht, hx, dite_true, dite_false]
    · simp only [ht, dite_false]
  | proj sn i e =>
    simp only []
    by_cases he : e < h
    · simp only [he, dite_true, hent e he]
    · simp only [he, dite_false]
  | _ => rfl

/-- The range substitution reads only the range: the first `i` handles of the list suffice. -/
theorem instRevRange_take {t : Handle} {L : List Handle} {i : Nat} (hi : i ≤ L.length) {σ : RState} :
    Red.instRevRangeF2 t (L.take i).toArray 0 i 0 σ = Red.instRevRangeF2 t L.toArray 0 i 0 σ := by
  have hw : (fun st => instRevRangeWF2 memoNever st t (L.take i).toArray 0 i 0) =
      (fun st => instRevRangeWF2 memoNever st t L.toArray 0 i 0) := by
    funext st
    have hsA : (L.take i).toArray.size = i := by simp; lia
    have hsB : L.toArray.size = L.length := by simp
    unfold instRevRangeWF2
    simp only [hsA, hsB, Nat.min_self, Nat.min_eq_left hi]
    rw [go_congr memoNever (A := (L.take i).toArray) (B := L.toArray) (n := i) (by lia) (by simp; lia)
      (fun x hx => by simp)]
  unfold Red.instRevRangeF2
  rw [hw]

/-- The stuck arm, the head not a constant. -/
theorem stuck_notconst {h cur : Handle} {hv : NodeE} {σ : RState} (hv1 : σ.store.viewE? h = some hv)
    (hnc : ∀ c us, hv ≠ .const c us) : whnfStuckHF2 fe e k d h cur σ = .ok (.done cur, σ) := by
  rw [whnfStuckHF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  cases hv <;> first | rfl | exact absurd rfl (hnc _ _)

/-- The stuck arm, the head a constant that is no recursor. -/
theorem stuck_norec {h cur cn us : Handle} {σ : RState} (hv1 : σ.store.viewE? h = some (.const cn us))
    (hnr : ∀ cvF2 mI rP isK rulesF2, fe.findV σ.store cn ≠ some (.recInfo cvF2 mI rP isK rulesF2)) :
    whnfStuckHF2 fe e k d h cur σ = .ok (.done cur, σ) := by
  rw [whnfStuckHF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only []
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.findC_run]
  cases hfv : fe.findV σ.store cn with
  | none => rfl
  | some ciF2 =>
    cases ciF2 <;> first | rfl | exact absurd hfv (hnr _ _ _ _ _)

/-- The stuck arm, a recursor whose level count or argument count does not fit. -/
theorem stuck_nofit {h cur cn us : Handle} {cvF2 : CValH} {mI rP : Nat} {isK : Bool} {rulesF2 : List RecRuleH}
    {nus na : Nat} {σ : RState} (hv1 : σ.store.viewE? h = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cvF2 mI rP isK rulesF2)) (hus : σ.store.lsLen? us = some nus)
    (hna : Red.numArgsS σ.store cur 0 = some na) (ht : ¬ (nus = cvF2.lps.length ∧ mI + 1 ≤ na)) :
    whnfStuckHF2 fe e k d h cur σ = .ok (.done cur, σ) := by
  rw [whnfStuckHF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only []
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.findC_run, hf]
  simp only []
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.lsLen_run hus), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.numArgs_run hna),
    ite_eq_right ht]
  rfl

/-- The stuck arm, a recursor that fits: ι once, its rest of the spine re-applied. -/
theorem stuck_iota {h cur cn us : Handle} {cvF2 : CValH} {mI rP : Nat} {isK : Bool} {rulesF2 : List RecRuleH}
    {na : Nat} {args : List Handle} {σ : RState} (hv1 : σ.store.viewE? h = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cvF2 mI rP isK rulesF2)) (hus : σ.store.lsLen? us = some cvF2.lps.length)
    (hna : Red.numArgsS σ.store cur 0 = some na) (hle : mI + 1 ≤ na)
    (hargs : Red.appArgsAccS σ.store cur [] = some args) :
    whnfStuckHF2 fe e k d h cur σ =
      (do
        match ← iotaRecHF2 fe e k d cn us cvF2 mI rP isK rulesF2 args.toArray with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRangeF2 e'' args.toArray (mI + 1) args.toArray.size))
        | none => pure (.done cur)) σ := by
  rw [whnfStuckHF2, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  simp only []
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.findC_run, hf]
  simp only []
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.lsLen_run hus), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.numArgs_run hna),
    ite_eq_left ⟨rfl, hle⟩]
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appArgsArr_run hargs)]
  rfl

/-! ### The non-λ spine: the store facts its steps read (interning one application at a time) -/

namespace NL

open_if_ns ConLecheX86.Prove.F7.WhnfCore.NL
open ConLecheX86.Link

theorem mkApp_ok {σ σ1 : RState} {v a fa : Handle} (hwf : σ.store.WF2) (hdv : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ.store v)
    (hda : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ.store a) (hm : Red.mkAppF2 v a σ = .ok (fa, σ1)) :
    σ1.store.WF2 ∧ Store.Ext σ.store σ1.store ∧ σ1.store.decl = σ.store.decl ∧
      σ1.store.viewE? fa = some (.app v a) ∧ v < fa := by
  cases hi : σ.store.internE2 (.app v a) with
  | none =>
    have := ConLecheX86.Prove.F7.WhnfCore.NL.runW_none (f := (·.internE2 (.app v a))) (σ := σ)
      hi
    unfold Red.mkAppF2 Red.mkEF2 at hm
    rw [this] at hm
    cases hm
  | some p =>
    obtain ⟨h, st'⟩ := p
    have := ConLecheX86.Prove.F7.WhnfCore.NL.runW_some (f := (·.internE2 (.app v a))) (σ := σ)
      hi
    unfold Red.mkAppF2 Red.mkEF2 at hm
    rw [this] at hm
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.app v a)) hwf
      (by simp only [Store.KidsOK]; exact ⟨hdv, hda⟩) hi
    refine ⟨hwf', hX, ?_, viewE_of_node hN, hwf'.toWF.kids_lt hN v (by simp [Node.kids])⟩
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl

theorem app_err {ap : Handle} {v : Handle} {vv : NodeE} {args : Array Handle} {i : Nat} {σ : RState} {s : Stop}
    (hi : i < args.size) (hv : σ.store.viewE? v = some vv) (hnl : ∀ ty b, vv ≠ .lam ty b)
    (hm : Red.mkAppF2 v args[i] σ = .error s) : whnfAppHF2 fe e k d ap v args i σ = .error s := by
  rw [whnfAppHF2, dite_eq_left hi, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv)]
  cases vv with
  | lam ty b => exact absurd rfl (hnl ty b)
  | _ => exact ConLecheX86.Prove.F7.WhnfCore.NL.bind_err hm

theorem app_fail {ap : Handle} {v fa H : Handle} {vv hv : NodeE} {args : Array Handle} {i : Nat} {σ σ1 : RState}
    (hi : i < args.size) (hv1 : σ.store.viewE? v = some vv) (hnl : ∀ ty b, vv ≠ .lam ty b)
    (hm : Red.mkAppF2 v args[i] σ = .ok (fa, σ1)) (hA : Red.appFnS σ1.store fa = some H)
    (hHv : σ1.store.viewE? H = some hv)
    (hfail : ∀ cn us, hv = .const cn us → ∀ cvF2 mI rP isK rulesF2,
      fe.findV σ1.store cn = some (.recInfo cvF2 mI rP isK rulesF2) →
      ∃ na nus, Red.numArgsS σ1.store fa 0 = some na ∧ σ1.store.lsLen? us = some nus ∧
        ¬ (na = mI + 1 ∧ nus = cvF2.lps.length)) :
    whnfAppHF2 fe e k d ap v args i σ = whnfAppHF2 fe e k d ap fa args (i + 1) σ1 := by
  rw [whnfAppHF2, dite_eq_left hi, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  cases vv with
  | lam ty b => exact absurd rfl (hnl ty b)
  | _ =>
    simp only []
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok hm, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appFn_run hA), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hHv)]
    cases hv with
    | const cn us =>
      simp only []
      rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.findC_run]
      cases hfv : fe.findV σ1.store cn with
      | none => rfl
      | some ciF2 =>
        cases ciF2 with
        | recInfo cvF2 mI rP isK rulesF2 =>
          obtain ⟨na, nus, hna, hnus, hne⟩ := hfail cn us rfl cvF2 mI rP isK rulesF2 hfv
          simp only []
          rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.numArgs_run hna), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.lsLen_run hnus), ite_eq_right hne]
        | _ => rfl
    | _ => rfl

theorem app_iota {ap : Handle} {v fa H cn us : Handle} {vv : NodeE} {cvF2 : CValH} {mI rP : Nat} {isK : Bool}
    {rulesF2 : List RecRuleH} {args : Array Handle} {i : Nat} {σ σ1 : RState}
    (hi : i < args.size) (hv1 : σ.store.viewE? v = some vv) (hnl : ∀ ty b, vv ≠ .lam ty b)
    (hm : Red.mkAppF2 v args[i] σ = .ok (fa, σ1)) (hA : Red.appFnS σ1.store fa = some H)
    (hHv : σ1.store.viewE? H = some (.const cn us))
    (hf : fe.findV σ1.store cn = some (.recInfo cvF2 mI rP isK rulesF2))
    (hna : Red.numArgsS σ1.store fa 0 = some (mI + 1)) (hus : σ1.store.lsLen? us = some cvF2.lps.length) :
    whnfAppHF2 fe e k d ap v args i σ =
      (do
        match ← iotaRecHF2 fe e k d cn us cvF2 mI rP isK rulesF2 (← Red.appArgsArr fa) with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRangeF2 e'' args (i + 1) args.size))
        | none => whnfAppHF2 fe e k d ap fa args (i + 1)) σ1 := by
  rw [whnfAppHF2, dite_eq_left hi, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv1)]
  cases vv with
  | lam ty b => exact absurd rfl (hnl ty b)
  | _ =>
    simp only []
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok hm, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.appFn_run hA), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hHv)]
    simp only []
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok ConLecheX86.Prove.F7.WhnfCore.findC_run, hf]
    simp only []
    rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.numArgs_run hna), ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.lsLen_run hus), ite_eq_left ⟨rfl, rfl⟩]
    rfl

theorem mar_ok {β : Type} {g : Handle → RM β} {f f' : Handle} {args : Array Handle} {i j : Nat}
    {σ σ1 : RState} (hij : i < j) (hi : i < args.size) (hm : Red.mkAppF2 f args[i] σ = .ok (f', σ1)) :
    (Red.mkAppRangeF2 f args i j >>= g) σ = (Red.mkAppRangeF2 f' args (i + 1) j >>= g) σ1 := by
  rw [Red.mkAppRangeF2, dite_eq_left ⟨hij, hi⟩, bind_assoc, ConLecheX86.Prove.F7.WhnfCore.bind_ok hm]

theorem mar_err {β : Type} {g : Handle → RM β} {f : Handle} {args : Array Handle} {i j : Nat}
    {σ : RState} {s : Stop} (hij : i < j) (hi : i < args.size) (hm : Red.mkAppF2 f args[i] σ = .error s) :
    (Red.mkAppRangeF2 f args i j >>= g) σ = .error s := by
  rw [Red.mkAppRangeF2, dite_eq_left ⟨hij, hi⟩, bind_assoc, ConLecheX86.Prove.F7.WhnfCore.NL.bind_err hm]

theorem mar_stop {f : Handle} {args : Array Handle} {i j : Nat} (h : ¬ (i < j ∧ i < args.size)) :
    Red.mkAppRangeF2 f args i j = pure f := by
  rw [Red.mkAppRangeF2, dite_eq_right h]

theorem step_inv {σ0 σ' σ1 : RState} {H : Handle} {c : Nat} {v' fa : Handle} {args : Array Handle} {i : Nat}
    (hi : i < args.size) (hwf : σ'.store.WF2) (hlive : ∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ'.store a)
    (hdv : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ'.store v') (hI : ConLecheX86.Prove.F7.WhnfCore.NL.SInv σ0 H σ' v' c) (hm : Red.mkAppF2 v' args[i] σ' = .ok (fa, σ1)) :
    σ1.store.WF2 ∧ (∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ1.store a) ∧ ConLecheX86.Prove.F7.WhnfCore.NL.DE σ1.store fa ∧
      σ1.store.viewE? fa = some (.app v' args[i]) ∧ ConLecheX86.Prove.F7.WhnfCore.NL.SInv σ0 H σ1 fa (c + 1) := by
  have hda : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ'.store args[i] := ConLecheX86.Prove.F7.WhnfCore.NL.DE_of_live hwf.toWF (hlive _ (by simp))
  obtain ⟨hwf1, hX, hdecl, hvfa, hlt⟩ := mkApp_ok hwf hdv hda hm
  obtain ⟨hX0, hd0, hA, hN⟩ := hI
  refine ⟨hwf1, fun a ha => ConLecheX86.Prove.F7.WhnfCore.NL.live_ext hX (hlive a ha), ConLecheX86.Prove.F7.WhnfCore.NL.DE_of_live hwf1.toWF (by simp [ConLecheX86.Prove.F7.WhnfCore.LiveE', hvfa]), hvfa,
    ⟨hX0.trans hX, hdecl.trans hd0, ?_, ?_⟩⟩
  · rw [ConLecheX86.Prove.F7.WhnfCore.NL.appFnS_app hvfa hlt]; exact ConLecheX86.Prove.F7.WhnfCore.NL.appFnS_ext hX _ _ hA
  · rw [ConLecheX86.Prove.F7.WhnfCore.NL.numArgsS_app hvfa hlt, ConLecheX86.Prove.F7.WhnfCore.NL.numArgsS_ext hX _ _ _ hN]; rfl

theorem acc_gen {ap : Handle} {σ0 : RState} {H : Handle} {hvH : NodeE} {args : Array Handle}
    (hS : ConLecheX86.Prove.F7.WhnfCore.NL.SHead σ0 H hvH) :
    ∀ n i (σ' : RState) (v' : Handle) (c : Nat), args.size - i = n → σ'.store.WF2 →
      (∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ'.store a) → ConLecheX86.Prove.F7.WhnfCore.NL.DE σ'.store v' →
      (∀ ty b, σ'.store.viewE? v' ≠ some (.lam ty b)) → ConLecheX86.Prove.F7.WhnfCore.NL.SInv σ0 H σ' v' c →
      (∀ c', c ≤ c' → c' < c + n → ConLecheX86.Prove.F7.WhnfCore.NL.SFail fe σ0 hvH c') →
      whnfAppHF2 fe e k d ap v' args i σ' =
        (do let r ← Red.mkAppRangeF2 v' args i args.size; pure (WhnfStepH.done r)) σ' := by
  intro n
  induction n with
  | zero =>
    intro i σ' v' c hn _ _ _ _ _ _
    rw [whnfAppHF2, dite_eq_right (by lia), mar_stop (by lia), pure_bind]
  | succ n ih =>
    intro i σ' v' c hn hwf hlive hdv hnl hI hF
    have hi : i < args.size := by lia
    obtain ⟨w, hw⟩ := ConLecheX86.Prove.F7.WhnfCore.NL.viewE_of_DE hdv
    have hnlw : ∀ ty b, w ≠ .lam ty b := fun ty b h => hnl ty b (h ▸ hw)
    cases hm : Red.mkAppF2 v' args[i] σ' with
    | error s =>
      rw [app_err hi hw hnlw hm, mar_err (by lia) hi hm]
    | ok p =>
      obtain ⟨fa, σ1⟩ := p
      obtain ⟨hwf1, hlive1, hdfa, hvfa, hI1⟩ := step_inv hi hwf hlive hdv hI hm
      obtain ⟨hX0, hd0, hA, hN⟩ := hI1
      have hHv1 : σ1.store.viewE? H = some hvH := ConLecheX86.Prove.F7.WhnfCore.NL.viewE_ext hX0 hS.view
      rw [app_fail hi hw hnlw hm hA hHv1 ?_, mar_ok (by lia) hi hm]
      · exact ih (i + 1) σ1 fa (c + 1) (by lia) hwf1 hlive1 hdfa (by intro ty b; rw [hvfa]; simp)
          ⟨hX0, hd0, hA, hN⟩ (fun c' hc1 hc2 => hF c' (by lia) (by lia))
      · intro cn us hc cvF2 mI rP isK rulesF2 hf
        obtain ⟨m, hm0⟩ := hS.ls cn us hc
        refine ⟨c + 1, m, hN, ConLecheX86.Prove.F7.WhnfCore.NL.lsLen_ext hX0 hm0, ?_⟩
        rw [ConLecheX86.Prove.F7.WhnfCore.NL.findV_decl hd0] at hf
        exact hF c (Nat.le_refl _) (by lia) cn us hc cvF2 mI rP isK rulesF2 hf m hm0

theorem pre_gen {ap : Handle} {σ0 : RState} {H cn us : Handle} {cvF2 : CValH} {mI rP : Nat} {isK : Bool}
    {rulesF2 : List RecRuleH} {args : Array Handle} {J : Nat} (hJ : J < args.size)
    (hHv0 : σ0.store.viewE? H = some (.const cn us))
    (hf0 : fe.findV σ0.store cn = some (.recInfo cvF2 mI rP isK rulesF2))
    (hus0 : σ0.store.lsLen? us = some cvF2.lps.length) :
    ∀ n i (σ' : RState) (v' : Handle) (c : Nat), J - i = n → i ≤ J → σ'.store.WF2 →
      (∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ'.store a) → ConLecheX86.Prove.F7.WhnfCore.NL.DE σ'.store v' →
      (∀ ty b, σ'.store.viewE? v' ≠ some (.lam ty b)) → ConLecheX86.Prove.F7.WhnfCore.NL.SInv σ0 H σ' v' c → c + (J - i) = mI →
      whnfAppHF2 fe e k d ap v' args i σ' =
        (do
          let fa ← Red.mkAppRangeF2 v' args i (J + 1)
          let fargs ← Red.appArgsArr fa
          match ← iotaRecHF2 fe e k d cn us cvF2 mI rP isK rulesF2 fargs with
          | some e'' => pure (WhnfStepH.cont (← Red.mkAppRangeF2 e'' args (J + 1) args.size))
          | none => whnfAppHF2 fe e k d ap fa args (J + 1)) σ' := by
  intro n
  induction n with
  | zero =>
    intro i σ' v' c hn hiJ hwf hlive hdv hnl hI hc
    have hiJ' : i = J := by lia
    subst hiJ'
    have hi : i < args.size := hJ
    obtain ⟨w, hw⟩ := ConLecheX86.Prove.F7.WhnfCore.NL.viewE_of_DE hdv
    have hnlw : ∀ ty b, w ≠ .lam ty b := fun ty b h => hnl ty b (h ▸ hw)
    cases hm : Red.mkAppF2 v' args[i] σ' with
    | error s =>
      rw [app_err hi hw hnlw hm, mar_err (by lia) hi hm]
    | ok p =>
      obtain ⟨fa, σ1⟩ := p
      obtain ⟨hwf1, hlive1, hdfa, hvfa, hI1⟩ := step_inv hi hwf hlive hdv hI hm
      obtain ⟨hX0, hd0, hA, hN⟩ := hI1
      have hc' : c = mI := by lia
      subst hc'
      rw [app_iota hi hw hnlw hm hA (ConLecheX86.Prove.F7.WhnfCore.NL.viewE_ext hX0 hHv0) (by rw [ConLecheX86.Prove.F7.WhnfCore.NL.findV_decl hd0]; exact hf0) hN
        (ConLecheX86.Prove.F7.WhnfCore.NL.lsLen_ext hX0 hus0), mar_ok (by lia) hi hm, mar_stop (by lia), pure_bind]
  | succ n ih =>
    intro i σ' v' c hn hiJ hwf hlive hdv hnl hI hc
    have hi : i < args.size := by lia
    obtain ⟨w, hw⟩ := ConLecheX86.Prove.F7.WhnfCore.NL.viewE_of_DE hdv
    have hnlw : ∀ ty b, w ≠ .lam ty b := fun ty b h => hnl ty b (h ▸ hw)
    cases hm : Red.mkAppF2 v' args[i] σ' with
    | error s =>
      rw [app_err hi hw hnlw hm, mar_err (by lia) hi hm]
    | ok p =>
      obtain ⟨fa, σ1⟩ := p
      obtain ⟨hwf1, hlive1, hdfa, hvfa, hI1⟩ := step_inv hi hwf hlive hdv hI hm
      obtain ⟨hX0, hd0, hA, hN⟩ := hI1
      have hHv1 : σ1.store.viewE? H = some (.const cn us) := ConLecheX86.Prove.F7.WhnfCore.NL.viewE_ext hX0 hHv0
      rw [app_fail hi hw hnlw hm hA hHv1 ?_, mar_ok (by lia) hi hm]
      · exact ih (i + 1) σ1 fa (c + 1) (by lia) (by lia) hwf1 hlive1 hdfa
          (by intro ty b; rw [hvfa]; simp) ⟨hX0, hd0, hA, hN⟩ (by lia)
      · intro cn' us' hc cv' mI' rP' isK' rules' hf
        injection hc with h1 h2
        subst h1 h2
        rw [ConLecheX86.Prove.F7.WhnfCore.NL.findV_decl hd0, hf0] at hf
        injection hf with hf
        injection hf with h1 h2 _ _ _
        subst h1 h2
        exact ⟨c + 1, cvF2.lps.length, hN, ConLecheX86.Prove.F7.WhnfCore.NL.lsLen_ext hX0 hus0, by lia⟩

end NL

/-- **The non-λ spine with no ι test that holds** (`whnf_core__acc`): one application at a time, done. -/
theorem nl_acc {ap : Handle} {v : Handle} {vv : NodeE} {args : Array Handle} {σ : RState} (hwf : σ.store.WF2)
    (hv : σ.store.viewE? v = some vv) (hnl : ∀ ty b, vv ≠ .lam ty b) (hlive : ∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ.store a)
    (hno : ∀ H cn us cvF2 mI rP isK rulesF2 nv, Red.appFnS σ.store v = some H →
      σ.store.viewE? H = some (.const cn us) → fe.findV σ.store cn = some (.recInfo cvF2 mI rP isK rulesF2) →
      σ.store.lsLen? us = some cvF2.lps.length → Red.numArgsS σ.store v 0 = some nv → nv ≤ mI →
      mI - nv < args.size → False) :
    whnfAppHF2 fe e k d ap v args 0 σ = (do let r ← Red.mkAppRangeF2 v args 0 args.size; pure (WhnfStepH.done r)) σ := by
  have hdv : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ.store v := ConLecheX86.Prove.F7.WhnfCore.NL.DE_of_live hwf.toWF (by simp [ConLecheX86.Prove.F7.WhnfCore.LiveE', hv])
  obtain ⟨H, hA, hdH⟩ := ConLecheX86.Prove.F7.WhnfCore.NL.appFnS_DE v hdv
  obtain ⟨hvH, hHv⟩ := ConLecheX86.Prove.F7.WhnfCore.NL.viewE_of_DE hdH
  obtain ⟨nv, hnv⟩ := ConLecheX86.Prove.F7.WhnfCore.NL.numArgsS_DE v hdv
  have hS : ConLecheX86.Prove.F7.WhnfCore.NL.SHead σ H hvH := ⟨hHv, fun cn us hc => ConLecheX86.Prove.F7.WhnfCore.NL.DE_const_lsLen (hc ▸ hHv) hdH⟩
  refine NL.acc_gen hS (args.size - 0) 0 σ v nv rfl hwf hlive hdv
    (fun ty b h => hnl ty b (by rw [hv] at h; exact Option.some.inj h)) ⟨Store.Ext.refl _, rfl, hA, hnv⟩ ?_
  intro c' hc1 hc2 cn us hc cvF2 mI rP isK rulesF2 hf nus hus ⟨h1, h2⟩
  subst h2
  exact hno H cn us cvF2 mI rP isK rulesF2 nv hA (hc ▸ hHv) hf hus hnv (by lia) (by lia)

/-- **The non-λ spine whose ι test holds at step `j = mI - nv`** (`whnf_core__nl`): the first `j + 1`
applications (the earlier tests fail: too few arguments), ι once on their spine; ι's answer gets the rest of the
spine, or the loop goes on from step `j + 1` (`nl_post`). -/
theorem nl_pre {ap : Handle} {v H cn us : Handle} {vv : NodeE} {cvF2 : CValH} {mI rP nv : Nat}
    {isK : Bool} {rulesF2 : List RecRuleH} {args : Array Handle} {σ : RState} (hwf : σ.store.WF2)
    (hv : σ.store.viewE? v = some vv) (hnl : ∀ ty b, vv ≠ .lam ty b) (hlive : ∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ.store a)
    (hH : Red.appFnS σ.store v = some H) (hHv : σ.store.viewE? H = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cvF2 mI rP isK rulesF2)) (hus : σ.store.lsLen? us = some cvF2.lps.length)
    (hnv : Red.numArgsS σ.store v 0 = some nv) (hle : nv ≤ mI) (hj : mI - nv < args.size) :
    whnfAppHF2 fe e k d ap v args 0 σ =
      (do
        let fa ← Red.mkAppRangeF2 v args 0 (mI - nv + 1)
        let fargs ← Red.appArgsArr fa
        match ← iotaRecHF2 fe e k d cn us cvF2 mI rP isK rulesF2 fargs with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRangeF2 e'' args (mI - nv + 1) args.size))
        | none => whnfAppHF2 fe e k d ap fa args (mI - nv + 1)) σ := by
  have hdv : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ.store v := ConLecheX86.Prove.F7.WhnfCore.NL.DE_of_live hwf.toWF (by simp [ConLecheX86.Prove.F7.WhnfCore.LiveE', hv])
  exact NL.pre_gen hj hHv hf hus (mI - nv - 0) 0 σ v nv rfl (Nat.zero_le _) hwf hlive hdv
    (fun ty b h => hnl ty b (by rw [hv] at h; exact Option.some.inj h)) ⟨Store.Ext.refl _, rfl, hH, hnv⟩
    (by lia)

theorem nl_post {ap : Handle} {fa H cn us : Handle} {cvF2 : CValH} {mI rP : Nat} {isK : Bool} {rulesF2 : List RecRuleH}
    {args : Array Handle} {i : Nat} {σ : RState} (hwf : σ.store.WF2) (hlive : ∀ a ∈ args.toList, ConLecheX86.Prove.F7.WhnfCore.LiveE' σ.store a)
    (hfa : ConLecheX86.Prove.F7.WhnfCore.LiveE' σ.store fa) (hH : Red.appFnS σ.store fa = some H) (hHv : σ.store.viewE? H = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cvF2 mI rP isK rulesF2)) (hna : Red.numArgsS σ.store fa 0 = some (mI + 1))
    (hnl : ∀ ty b, σ.store.viewE? fa ≠ some (.lam ty b)) :
    whnfAppHF2 fe e k d ap fa args i σ = (do let r ← Red.mkAppRangeF2 fa args i args.size; pure (WhnfStepH.done r)) σ := by
  have hdH : ConLecheX86.Prove.F7.WhnfCore.NL.DE σ.store H := ConLecheX86.Prove.F7.WhnfCore.NL.DE_of_live hwf.toWF (by simp [ConLecheX86.Prove.F7.WhnfCore.LiveE', hHv])
  have hS : ConLecheX86.Prove.F7.WhnfCore.NL.SHead σ H (.const cn us) := ⟨hHv, fun cn' us' hc => ConLecheX86.Prove.F7.WhnfCore.NL.DE_const_lsLen (hc ▸ hHv) hdH⟩
  refine NL.acc_gen hS (args.size - i) i σ fa (mI + 1) rfl hwf hlive (ConLecheX86.Prove.F7.WhnfCore.NL.DE_of_live hwf.toWF hfa) hnl
    ⟨Store.Ext.refl _, rfl, hH, hna⟩ ?_
  intro c' hc1 hc2 cn' us' hc cv' mI' rP' isK' rules' hf' nus hus ⟨h1, h2⟩
  injection hc with e1 e2
  subst e1 e2
  rw [hf] at hf'
  injection hf' with hf'
  injection hf' with _ e3 _ _ _
  subst e3
  lia

end More

end ConLecheX86.F2.Prove.F7.WhnfCore
