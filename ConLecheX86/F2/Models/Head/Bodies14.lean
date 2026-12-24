-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Head.Machine
public import ConLecheX86.F2.Models.HeadTyRaw
public import ConLecheX86.F2.Models.Bodies
public import ConLecheX86.F2.Models.Moved

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Model.WhnfCoreH

variable (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) (k : KnotH)

/-- What a run that wants no field is given. -/
def wmPm (d : Nat) : WmP := { fe := fe, eager := eager, k := k, C := C fe eager k, d := d }

/-- **`whnf`'s body.** -/
def whnfBodyW (d : Nat) (e : Handle) : RM Handle := do
  let loop : RM Handle := whnfLoopFH k fe d ConLecheX86.Link.RoundBudget.ownRounds e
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
      whnfAppH fe eager k d e v args 0
  | .proj sn i pe => do
    match ← (if cheap then pure none else wmProjH (wmPm C fe eager k d) pe sn i) with
    | some f => pure (.cont f)
    | none =>
      let c ← if cheap then k.whnfCore true d pe else k.whnf d pe
      match ← reduceProjCoreH fe sn i c with
      | some m' => pure (.cont m')
      | none => pure (.done e)
  | .letE _ v b => do
    let e' ← asks (Red.inst1 b v)
    pure (.cont e')
  | .bvar _ => throw .decline

/-- What `wm_core` is given where it stands in the place of `whnfCore`: no definition's rank is above this one, so nothing is unfolded. -/
def wmPt (d : Nat) : WmP := { wmPm C fe eager k d with rank := 2 ^ 64 - 1 }

/-- **The head machine for the rest of a cheap question**: `wm_core` on the closed term `e` with no unfolding; none where `e` is open or there is no room. -/
def coreAgainH (d : Nat) (e : Handle) : RM (Option Handle) := do
  if (← lbrM e) = 0 then wmCoreH (wmPt C fe eager k d) e 0 [e] 1 else pure none

/-- The counted steps that a cheap question makes before the head machine is asked: four, a projection's own first step beside them. -/
def coreTurns : NodeE → Nat
  | .proj .. => 5
  | _ => 4

/-- `whnfCoreLoopP` over `whnfCoreStepW`. In the cheap mode the steps are counted, those of a recursor at a constant head apart (`r`: how many are left): at the last
one the head machine is asked for the term that has come, and its answer is this question's; without one the loop goes on and the count begins again. -/
def whnfCoreLoopW (d : Nat) (cheap : Bool) : Nat → Nat → List Handle → Handle → RM Handle
  | 0, _, _, _ => throw .exhausted
  | n + 1, r, pend, e => do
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
          if cheap && key then
            if r = 1 then
              match ← coreAgainH C fe eager k d e' with
              | some a => pure a
              | none => whnfCoreLoopW d cheap n 4 (pushKey st e pend) e'
            else whnfCoreLoopW d cheap n (r - 1) (pushKey st e pend) e'
          else whnfCoreLoopW d cheap n r (pushKey st e pend) e'

/-- In the cheap mode the step is `whnfCoreStepH`'s. -/
theorem whnfCoreStepW_cheap (d : Nat) (h e : Handle) : whnfCoreStepW C fe eager k d true h e = whnfCoreStepH fe eager k d true h e := by
  unfold whnfCoreStepW whnfCoreStepH
  rfl

/-- **`whnfCore`'s body.** -/
def whnfCoreBodyW (cheap : Bool) (d : Nat) (e : Handle) : RM Handle := do
  let v ← Red.view e
  whnfCoreLoopW C fe eager k d cheap whnfCoreLoopFuel (coreTurns v) [] e

def headBodies (F : RawFns) (dq : Bool → KnotH → Nat → Handle → Handle → RM Bool) : Bodies :=
  { m3BodiesU5 fe with
    whnfCore := fun eager k c => whnfCoreBodyW C fe eager k c
    whnf := fun eager k => whnfBodyW C fe eager k
    infer := fun eager k d e => inferBodyRH F eager k fe d e
    defeq := fun eager k d a b => movedH fe eager d a b (dq eager k d a b) }

end ConLecheX86.Link.Head
