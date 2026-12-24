import Lean
import X86WP.Loop.Tactic

open Kraken.X64

namespace ConLecheX86.F2.Gen.HideBV

@[irreducible] def HidK (p : Prop) : Prop := p

open Lean Meta Elab Tactic

def isBVEq (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  unless t.isAppOfArity ``Eq 3 do return false
  let α ← whnfR (← instantiateMVars (t.getArg! 0))
  unless α.isAppOfArity ``BitVec 1 do return false
  let n ← instantiateMVars (α.getArg! 0)
  return n.nat? == some 64 || n.rawNatLit? == some 64

/-- The narrow rule of `xrunHN`: an equation of 64-bit vectors whose right side is a sum or a difference and whose
left side is not a list read at a numeral. -/
def isBVEqN (t : Expr) : MetaM Bool := do
  unless ← isBVEq t do return false
  let t := (← instantiateMVars t).consumeMData
  let lhs := (← instantiateMVars (t.getArg! 1)).consumeMData
  if lhs.isAppOfArity ``List.getD 4 then
    let i := (← instantiateMVars (lhs.getArg! 2)).consumeMData
    if i.nat?.isSome || i.rawNatLit?.isSome then return false
  let rhs := (← instantiateMVars (t.getArg! 2)).consumeMData
  return rhs.isAppOfArity ``HAdd.hAdd 6 || rhs.isAppOfArity ``HSub.hSub 6

def swapAll (g : MVarId) (pred : LocalDecl → MetaM Bool) (hide : Bool) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless ← pred d do continue
    let ty ← instantiateMVars d.type
    let newTy := if hide then mkApp (mkConst ``HidK) ty else ty.consumeMData.getArg! 0
    g ← g.replaceLocalDeclDefEq d.fvarId newTy
  return g
/-- Wrap every bit-vector equation of the context in `HidK` (`narrow`: only those of `isBVEqN`), except the
hypotheses named in `keep`. -/
def hideAll (keep : Array Name) (narrow : Bool := false) : TacticM Unit := withMainContext do
  let g ← swapAll (← getMainGoal) (fun d => do
    if keep.contains d.userName then return false
    if narrow then isBVEqN d.type else isBVEq d.type) true
  replaceMainGoal [g]

/-- Wrap every 64-bit vector equation of the context in `HidK`. -/
elab "bv_hideK" : tactic => hideAll #[]

/-- Wrap every 64-bit vector equation of the context in `HidK`, except `h₁ .. hₙ`. -/
elab "bv_hideK" " [" hs:ident,* "]" : tactic => hideAll (hs.getElems.map (·.getId))

/-- Wrap in `HidK` only the 64-bit vector equations with a sum or a difference on the right (`isBVEqN`). -/
elab "bv_hideKN" : tactic => hideAll #[] (narrow := true)

/-- Unwrap every `HidK` hypothesis of the context, each at its place. -/
elab "bv_showK" : tactic => withMainContext do
  let g ← swapAll (← getMainGoal) (fun d => do
    return (← instantiateMVars d.type).consumeMData.isAppOfArity ``HidK 1) false
  replaceMainGoal [g]

def pruneBudgetK : Nat := 20000

/-- xrun's own step for an infeasible path (`X86WP.Loop.Tac.prune`: the branch tests read as `=`/`≠` by `simp only`,
then `contradiction`; the structural search where that throws), on the main goal: closes it when the path is
infeasible, else leaves it unchanged. `xrunH` runs it on every goal it leaves, after the equations are given back: with
them hidden, xrun's prune cannot see `h0 : rax = 0` against a `jnz` test and leaves that arm open. -/
elab "bv_pruneK" : tactic => do
  let g ← getMainGoal
  let saved ← saveState
  let made := (← getThe Core.State).nextMacroScope
  let namesBack : TacticM Unit := modifyThe Core.State fun s => { s with nextMacroScope := made }
  let closed ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := pruneBudgetK * 1000 })
      (Core.withCurrHeartbeats do
        match ← X86WP.Loop.Tac.pruneOld g with
        | some r => return r
        | none => namesBack; X86WP.Loop.Tac.pruneStruct g))
    (fun _ => do saved.restore; namesBack; pure false)
  if closed then
    setGoals []

/-- `xrun hk` with the context's bit-vector equations hidden from the side-goal search. -/
macro "xrunH " hk:term : tactic =>
  `(tactic| (bv_hideK; xrun $hk; all_goals bv_showK; all_goals bv_pruneK))

/-- `xrun hk stops T` with the context's bit-vector equations hidden from the side-goal search. -/
macro "xrunH " hk:term:max " stops " st:term:max : tactic =>
  `(tactic| (bv_hideK; xrun $hk stops $st; all_goals bv_showK; all_goals bv_pruneK))

/-- `xrunH` with the narrow rule (`isBVEqN`: only equations with a sum or a difference on the right hidden; list reads
at a numeral and `r = ofNat n` stay visible): for a step whose side goal needs such an equation. -/
macro "xrunHN " hk:term : tactic =>
  `(tactic| (bv_hideKN; xrun $hk; all_goals bv_showK; all_goals bv_pruneK))

/-- `xrunHN hk stops T`. -/
macro "xrunHN " hk:term:max " stops " st:term:max : tactic =>
  `(tactic| (bv_hideKN; xrun $hk stops $st; all_goals bv_showK; all_goals bv_pruneK))

/-- `xrunH` keeping the named equations visible: for a step whose side goal NEEDS one of them. -/
macro "xrunHKeep " "[" hs:ident,* "] " hk:term : tactic =>
  `(tactic| (bv_hideK [$hs,*]; xrun $hk; all_goals bv_showK; all_goals bv_pruneK))

/-- `xrunHKeep [..] hk stops T`. -/
macro "xrunHKeep " "[" hs:ident,* "] " hk:term:max " stops " st:term:max : tactic =>
  `(tactic| (bv_hideK [$hs,*]; xrun $hk stops $st; all_goals bv_showK; all_goals bv_pruneK))

/-- Any tactic (`xstep`, `xcut` ..) run with the context's bit-vector equations hidden, then given back. -/
macro "bv_hiddenK " t:tacticSeq : tactic =>
  `(tactic| (bv_hideK; ($t); all_goals bv_showK))

end ConLecheX86.F2.Gen.HideBV
