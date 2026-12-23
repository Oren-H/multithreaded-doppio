-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Head.Machine
public import ConLecheX86.F2.Models.Bodies

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Model.WhnfCoreH

variable (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) (k : KnotH)

/-- What a run that wants no field is given. -/
def wmPm (d : Nat) : WmP := { fe := fe, eager := eager, k := k, C := C fe eager k, d := d }

/-- **`whnf`'s body.** -/
def whnfBodyW (d : Nat) (e : Handle) : RM Handle := do
  let loop : RM Handle := whnfLoopFH k fe d whnfLoopFuel e
  if (← lbrM e) = 0 then
    match ← wmRunH (wmPm C fe eager k d) e with
    | some (v, _) => pure v
    | none => loop
  else loop

/-- `whnfCoreStepP` with `wm_proj` in the full mode's projection step. -/
def whnfCoreStepW (d : Nat) (cheap : Bool) (h e : Handle) : RM WhnfStepH := do
  match ← Red.view e with
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .natLit _ | .strLit _ =>
    pure (.done e)
  | .app _ _ =>
    if ← Red.isStuckHead h then whnfStuckH fe eager k d h e
    else do
      let args ← Red.appArgsArr e
      let v ← k.whnfCore cheap d h
      whnfAppH fe eager k d v args 0
  | .proj sn i pe => do
    match ← (if cheap then pure none else wmProjH (wmPm C fe eager k d) pe sn i) with
    | some f => pure (.cont f)
    | none =>
      let c ← if cheap then k.whnfCore true d pe else k.whnf d pe
      match ← reduceProjCoreH fe sn i c with
      | some m' => pure (.cont m')
      | none => pure (.done e)
  | .letE _ v b => do
    let e' ← Red.inst1 b v
    pure (.cont e')
  | .bvar _ => throw .decline

/-- `whnfCoreLoopP` over `whnfCoreStepW`. -/
def whnfCoreLoopW (d : Nat) (cheap : Bool) : Nat → List Handle → Handle → RM Handle
  | 0, _, _ => throw .exhausted
  | n + 1, pend, e => do
    let v ← Red.view e
    if easyN v then
      storeChainFH fe eager cheap pend [] e
      pure e
    else
      let h ← Red.appFn e
      let hv ← Red.view h
      let key := keyN hv v
      match ← (if key && !cheap then whnfCoreLookupH fe eager false e else pure none) with
      | some r =>
        storeChainFH fe eager cheap pend [] r
        pure r
      | none =>
        match ← whnfCoreStepW C fe eager k d cheap h e with
        | .done r =>
          let st := !cheap && storesDone key v e r
          storeChainFH fe eager cheap (pushKey st e pend) [] r
          pure r
        | .cont e' =>
          let st := !cheap && key
          whnfCoreLoopW d cheap n (pushKey st e pend) e'

/-- In the cheap mode the step is `whnfCoreStepH`'s. -/
theorem whnfCoreStepW_cheap (d : Nat) (h e : Handle) : whnfCoreStepW C fe eager k d true h e = whnfCoreStepH fe eager k d true h e := by
  unfold whnfCoreStepW whnfCoreStepH
  rfl

/-- **`whnfCore`'s body.** -/
def whnfCoreBodyW (cheap : Bool) (d : Nat) (e : Handle) : RM Handle := whnfCoreLoopW C fe eager k d cheap whnfCoreLoopFuel [] e

def headBodies (dq : Bool → KnotH → Nat → Handle → Handle → RM Bool) : Bodies :=
  { m3BodiesU5 fe with
    whnfCore := fun eager k c => whnfCoreBodyW C fe eager k c
    whnf := fun eager k => whnfBodyW C fe eager k
    defeq := dq }

end ConLecheX86.Link.Head
