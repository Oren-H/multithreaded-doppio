-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.StructInstall
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## The type former's stage -/

def checkSumTele (n : Nat) (cvTa₀ : CValH) : AM σ (CValH × Handle) := do
  match ← stripPis n cvTa₀.type with
  | some (_, body) =>
    if (← tagOf body) == ETag.sort then
      match ← viewSort body with
      | none => failDanglingE
      | some s => pure (cvTa₀, s)
    else fail (.invalid "direct sum: type former does not reduce to a sort")
  | none => fail (.invalid "direct sum: type former does not reduce to a sort")

/-! ## The constructors' stage -/

def fieldDomsResolve (fe₀ : EnvV) : List Handle → AM σ Bool
  | [] => pure true
  | x :: xs => do
    let t ← fvarTypeD x
    if ← constsResolveFFast fe₀ t then fieldDomsResolve fe₀ xs else pure false

def idxArgsResolve (fe₀ : EnvV) : List Handle → AM σ Bool
  | [] => pure true
  | e :: es => do
    if ← constsResolveFFast fe₀ e then idxArgsResolve fe₀ es else pure false

def checkSumCtor (mode : CheckMode) (fe₀ fe : EnvV) (T : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool)
    (cvC : CValH) (nF : Nat) (cvTa : CValH) : AM σ Unit := do
  checkConstantVal mode fe cvC false false false
  let (_, cbody) ← unwrapOr (← stripPis (nP + nF) cvC.type)
    (.notImplemented "direct sum: constructor telescope")
  unless ← structCtorResidOk T lps nP nF nIdx cbody do
    fail (.invalid "direct sum: invalid constructor return type")
  let cq ← unwrapOr (← openPisAtFvarsF nP cvC.type 0)
    (.notImplemented "direct sum: constructor telescope")
  let tq ← unwrapOr (← openPisAtFvarsF nP cvTa.type 0)
    (.notImplemented "direct sum: type former telescope")
  let tdoms ← fvarTypeDs tq.1
  checkStructDomsAt mode fe 0 cq.1 tdoms nP
  let xq ← unwrapOr (← openPisAtFvarsF nF cq.2 nP)
    (.notImplemented "direct sum: constructor field telescope")
  let us ← paramLevels lps
  let hd ← internE (.const T us)
  let xfn ← getAppFn coreWalkFuel xq.2
  let xargs ← getAppArgs coreWalkFuel xq.2
  unless xfn == hd && xargs.take nP == cq.1 && xargs.length == nP + nIdx do
    fail (.notImplemented "direct sum: opened constructor residual")
  let idxArgs := xargs.drop nP
  unless ← fieldDomsResolve fe₀ xq.1 do
    fail (.notImplemented "direct sum: field domain after the block")
  unless ← idxArgsResolve fe₀ idxArgs do
    fail (.invalid "direct sum: index expression mentions the block")
  checkStructFieldSortsI mode fe isProp large resSort nP xq.1 idxArgs nF

def checkSumCtors (mode : CheckMode) (fe₀ fe : EnvV) (T : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool)
    (cvTa : CValH) : List (CValH × Nat) → AM σ Unit
  | [] => pure ()
  | c :: cs => do
    checkSumCtor mode fe₀ fe T lps nP nIdx resSort isProp large c.1 c.2 cvTa
    checkSumCtors mode fe₀ fe T lps nP nIdx resSort isProp large cvTa cs

def consSumCtors (nP : Nat) (T : Handle) : List (CValH × Nat) → EnvV → EnvV
  | [], fe => fe
  | c :: cs, fe => consSumCtors nP T cs (fe.push (.ctorInfo c.1 nP c.2 T))

end ConLecheX86.Model.Ind
