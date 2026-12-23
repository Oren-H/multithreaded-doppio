import ConLecheX86.Prove.F11.G4.P0bRCalls

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P0bRCalls

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0b ConLecheX86.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCode (code code_eq_text)

set_option linter.unusedSectionVars false
variable [XHost] (T : TierI)

/-! ## Helpers -/

/-! ## The registers of a call's entry state (as `callEntry_rdi`) -/

open Lean Meta Elab Tactic in
partial def kAtom (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if !e.hasFVar || e.isFVar then return true
  match e with
  | .proj _ _ b => kAtom b
  | .app .. =>
    match e.getAppFn with
    | .const n _ =>
      let args := e.getAppArgs
      if let some info ← getProjectionFnInfo? n then
        if !info.fromClass && args.size == info.numParams + 1 then return ← kAtom args[args.size - 1]!
        return false
      if n == ``UInt64.ofBitVec && args.size == 1 then return ← kAtom args[0]!
      return false
    | _ => return false
  | _ => return false

open Lean Meta Elab Tactic in
def fieldValue (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``UInt64.ofBitVec 1 then e.appArg! else e

open Lean Meta Elab Tactic in
partial def collectVals (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let add (acc : Array Expr) (v : Expr) : MetaM (Array Expr) := do
    let v := fieldValue v
    if v.hasLooseBVars || v.hasMVar then return acc
    if ← kAtom v then return acc
    if acc.contains v then return acc
    return acc.push v
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mut acc := acc
    if f.isConstOf ``Reg64s.mk then
      for a in args do acc ← add acc a
      return acc
    if f.isConstOf ``Reg64s.set64 && args.size == 3 then
      acc ← add acc args[2]!
      return ← collectVals args[0]! acc
    if f.isConstOf ``Reg64s.set && args.size == 4 then
      acc ← add acc args[3]!
      return ← collectVals args[0]! acc
    if f.isConstOf ``MachineData.mk then
      for a in args, i in [0:args.size] do
        if i == 0 then acc ← collectVals a acc else acc ← add acc a
      return acc
    acc ← collectVals f acc
    for a in args do acc ← collectVals a acc
    return acc
  | .lam _ t b _ | .forallE _ t b _ => do collectVals b (← collectVals t acc)
  | .letE _ t v b _ => do collectVals b (← collectVals v (← collectVals t acc))
  | .mdata _ b => collectVals b acc
  | .proj _ _ b => collectVals b acc
  | _ => return acc

open Lean Meta Elab Tactic in
def replaceTerm (t v x : Expr) : Expr :=
  t.replace fun e => if e == v then some x else none

open Lean Meta Elab Tactic in
def atomize (g : MVarId) (v : Expr) (xn hn : Name) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let ty ← inferType v
  withLocalDeclD xn ty fun x => do
    withLocalDeclD hn (← mkEq v x) fun h => do
      let g' ← mkFreshExprSyntheticOpaqueMVar (replaceTerm t v x) (← g.getTag)
      g.assign (mkApp2 (← mkLambdaFVars #[x, h] g') v (← mkEqRefl v))
      return g'.mvarId!

open Lean Meta Elab Tactic in
elab "xatomsC" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let vals ← g.withContext do collectVals t #[]
  let vals := vals.qsort (fun a b => a.sizeWithoutSharing > b.sizeWithoutSharing)
  let mut g := g
  let mut t := t
  let mut n := 0
  for v in vals do
    unless (t.find? (· == v)).isSome do continue
    g ← atomize g v (Name.mkSimple s!"xv{n + 1}") (Name.mkSimple s!"hxv{n + 1}")
    t ← instantiateMVars (← g.getType)
    n := n + 1
  replaceMainGoal [g]
  if n == 0 then logInfo "xatoms: no computed value in a stepped record"

open Lean Meta Elab Tactic in
elab "xunatomC" " at " h:ident : tactic => withMainContext do
  for d in (← getLCtx) do
    let s := d.userName.toString
    if s.startsWith "hxv" then
      evalTactic (← `(tactic| try rw [← $(mkIdent d.userName):ident] at $h:ident))

open Lean Meta Elab Tactic in
elab "xunatomG" : tactic => withMainContext do
  for d in (← getLCtx) do
    let s := d.userName.toString
    if s.startsWith "hxv" then
      evalTactic (← `(tactic| try rw [← $(mkIdent d.userName):ident]))

end ConLecheX86.Prove.F11.G4.P0bRCalls
