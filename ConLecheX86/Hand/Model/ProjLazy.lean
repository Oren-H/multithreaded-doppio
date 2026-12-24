-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3a.WhnfCore
public import ConLecheX86.M3c.Whnf

@[expose] public section

namespace ConLecheX86.Hand.Model.ProjLazy

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH

/-- The answer of `kr_x_seen(pe)` (`kr_x_seen.s`) at `s`: the key's R bit clear (the machine's `F_NRES` set) 2; a
record of `pe` its mark `seen` (the raw word of slot 7, `XR_SLOT_SEEN`); no record and room (`xPut`'s own limits, the
machine's `S_XMAP_LIMIT` and `S_XREC_LIMIT` tests) 0; no record and no room 2. -/
def seenAns (s : RState) (pe : Handle) : Nat :=
  if s.store.resBit pe then
    match s.xrec[pe]? with
    | some x => x.seen
    | none => if s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim then 0 else 2
  else 2

def seenPut (s : RState) (pe : Handle) : RState :=
  if s.store.resBit pe then s.xPut pe fun x => { x with seen := 1 } else s

/-- **The model of `kr_x_seen(pe)`**: the answer `seenAns` and the write `seenPut`. -/
def xSeenH (pe : Handle) : RM Nat := do
  let s ← get
  set (seenPut s pe)
  pure (seenAns s pe)

def markMoves (s : RState) (pe : Handle) : Bool :=
  if s.store.resBit pe then
    match s.xrec[pe]? with
    | some x => decide (x.seen ≠ 1)
    | none => decide (s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim)
  else false

def askSeenH (pe : Handle) : RM Nat := do
  let s ← get
  let a ← xSeenH pe
  if markMoves s pe then asks (pure a) else pure a

/-- `xSeenH` as a state function. -/
theorem xSeenH_run (pe : Handle) (s : RState) : xSeenH pe s = .ok (seenAns s pe, seenPut s pe) := rfl

section

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat)

/-- The body under exactly `n` leading lambdas of `t`, or `none`. -/
def peelLamsH : Nat → Handle → RM (Option Handle)
  | 0, t => pure (some t)
  | n + 1, t => do
    match ← Red.view t with
    | .lam _ body => peelLamsH n body
    | _ => pure none

def opNameH (c : Handle) : Bool :=
  (M3c.natBinOpOfH? fe c).isSome || M3c.wkIs fe c .byteArraySizeName || M3c.wkIs fe c .byteArrayGetAsNatName

/-- **The model of `const_inst_at(h, e)`**: the term `e` at the levels of the const node `h` (the level names of its record);
no record: `.exhausted`. The constant cache is not touched. -/
def constInstH (h e : Handle) : RM Handle := do
  match ← Red.view h with
  | .const n us =>
    match ← Red.findC fe n with
    | some ci => instLevelParamsH ci.cv.lps us e
    | none => throw .exhausted
  | _ => throw .exhausted

/-- The part `t` of the value of the constant `h`, at the constant's levels: `t` itself where the constant cache holds the value
(then `t` was taken from it), else `constInstH`. -/
def atLevelsH (h t : Handle) : RM Handle := do
  match ← probeConstVal h with
  | some _ => pure t
  | none => asks (constInstH fe h t)

/-- The body `b` and the field `f` at the constant's levels, as the mark's answer `a` wants them: both as they are where the constant
cache holds the value; else at `a = 0` the field alone (`constInstH`), and otherwise the body under the `na` lambdas of the value
at the levels, through the cache (`none` where they are not `na` lambdas). -/
def partsAtH (h : Handle) (na a : Nat) (b f : Handle) : RM (Option (Handle × Handle)) := do
  match ← probeConstVal h with
  | some _ => pure (some (b, f))
  | none =>
    if a = 0 then do
      let f' ← asks (constInstH fe h f)
      pure (some (b, f'))
    else do
      let v ← asks (M3c.constValH fe h)
      match ← peelLamsH na v with
      | some b' => pure (some (b', f))
      | none => pure none

/-- `proj_lazy` from the head `h` of `pe` and its argument count `na`, after the probe. -/
def projLazyAtH (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) : RM (Option Handle) := do
  match ← Red.view h with
  | .const c us =>
    if na = 2 ∧ (← M3c.levelsNilQH us) ∧ opNameH fe c then pure none else
    if na = 1 ∧ (← M3c.levelsNilQH us) ∧ (M3c.wkIs fe c .natSuccName ∨ M3c.wkIs fe c .byteArraySizeName) then pure none else
    match ← Red.findC fe c with
    | some (.defnInfo cv x _) =>
      if (← Red.lsLen us) = cv.lps.length then do
        let kv ← probeConstVal h
        match ← peelLamsH na (kv.getD x) with
        | some b =>
          match ← Red.view b with
          | .strLit _ => pure none
          | _ =>
            match ← reduceProjCoreH fe sn i b with
            | none => pure none
            | some f => do
              match ← Red.view (← Red.appFn b) with
              | .const kk _ =>
                if M3c.wkIs fe kk .natSuccName ∨ opNameH fe kk then pure none
                else if na = 0 then do
                  let f' ← atLevelsH fe h f
                  pure (some f')
                else do
                  let a ← askSeenH pe
                  if 1 < a then pure none
                  else
                    match ← partsAtH fe h na a b f with
                    | none => pure none
                    | some (b', f') => do
                      let args ← Red.appArgsArr pe
                      if a = 0 then do
                        let r ← askRangeH f' args 0 na
                        pure (some r)
                      else do
                        let e' ← askRangeH b' args 0 na
                        putUM fe eager .whnf pe e'
                        reduceProjCoreH fe sn i e'
              | _ => pure none
        | none => pure none
      else pure none
    | _ => pure none
  | _ => pure none

/-- **The model of `proj_lazy(pe, sn, i, d)`**: the field of the one-delta case, or `none`. The tower's `whnf` memo
is probed first, right after the tag test (`proj_lazy__probe`). -/
def projLazyH (sn : Handle) (i : Nat) (pe : Handle) : RM (Option Handle) := do
  match ← Red.view pe with
  | .app _ _ => do
    match ← probeU fe eager .whnf pe with
    | some _ => pure none
    | none => do
      let na ← Red.numArgs pe
      let h ← Red.appFn pe
      projLazyAtH fe eager sn i pe h na
  | .const _ _ => do
    match ← probeU fe eager .whnf pe with
    | some _ => pure none
    | none => projLazyAtH fe eager sn i pe pe 0
  | _ => pure none

/-- `whnfCoreStepH` with the one-delta lazy projection first in the full mode's projection step. -/
def whnfCoreStepP (cheap : Bool) (h e : Handle) : RM WhnfStepH := do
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
    match ← (if cheap then pure none else projLazyH fe eager sn i pe) with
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

/-- `whnfCoreLoopH` over `whnfCoreStepP`. -/
def whnfCoreLoopP (cheap : Bool) : Nat → List Handle → Handle → RM Handle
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
        match ← whnfCoreStepP fe eager k d cheap h e with
        | .done r =>
          let st := !cheap && storesDone key v e r
          storeChainFH fe eager cheap (pushKey st e pend) [] r
          pure r
        | .cont e' =>
          let st := !cheap && key
          whnfCoreLoopP cheap n (pushKey st e pend) e'

/-- In the cheap mode the step is `whnfCoreStepH`'s. -/
theorem whnfCoreStepP_cheap (h e : Handle) :
    whnfCoreStepP fe eager k d true h e = whnfCoreStepH fe eager k d true h e := by
  unfold whnfCoreStepP whnfCoreStepH
  rfl

end

def whnfCoreBodyP (fe : EnvV) (eager : Bool) (k : KnotH) (cheap : Bool) (d : Nat) (e : Handle) :
    RM Handle :=
  whnfCoreLoopP fe eager k d cheap whnfCoreLoopFuel [] e

end ConLecheX86.Hand.Model.ProjLazy
