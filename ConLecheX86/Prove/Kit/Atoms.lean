import Lean
import X86WP.Core

open Kraken.X64

open Lean Meta Elab Tactic

namespace ConLecheX86.Prove.Kit

/-- A term the kernel compares cheaply with an old field: no free variable at all (a literal), a free
variable, or a projection chain over one (`s.regs.rbx`, `s.regs.rbx.toBitVec`). -/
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

/-- The value inside a register field (`{ toBitVec := v }`, `UInt64.ofBitVec v`), so the atom has the type
the rules and facts speak of. -/
def fieldValue (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``UInt64.ofBitVec 1 then e.appArg! else e

/-- The computed values in stepped records: the non-atomic fields of `Reg64s.mk`, the status and vector
fields of `MachineData.mk`, the written values of `Reg64s.set64` / `Reg64s.set`. Terms under a binder of
the goal (loose bound variables) are left. -/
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

/-- Replace every occurrence of the closed term `v` in `t` by `x`, syntactically (no unification, no type
check: the kernel checks the resulting proof). -/
def replaceTerm (t v x : Expr) : Expr :=
  t.replace fun e => if e == v then some x else none

/-- One atom: the goal `T[v]` becomes `T[x]` with `x : τ`, `h : v = x` in the context; the proof of the old goal
is `(fun x h => ?new) v rfl`. -/
def atomize (g : MVarId) (v : Expr) (xn hn : Name) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let ty ← inferType v
  withLocalDeclD xn ty fun x => do
    withLocalDeclD hn (← mkEq v x) fun h => do
      let g' ← mkFreshExprSyntheticOpaqueMVar (replaceTerm t v x) (← g.getTag)
      g.assign (mkApp2 (← mkLambdaFVars #[x, h] g') v (← mkEqRefl v))
      return g'.mvarId!

elab "xatoms" : tactic => do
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

elab "xatom " e:term " as " x:ident " with " h:ident : tactic => withMainContext do
  let v ← instantiateMVars (← Lean.Elab.Tactic.elabTerm e none)
  let g ← getMainGoal
  let mut deps : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if ((← instantiateMVars d.type).find? (· == v)).isSome then deps := deps.push d.fvarId
  let tg ← instantiateMVars (← g.getType)
  if deps.isEmpty && (tg.find? (· == v)).isNone then
    throwError "xatom: the term {v} occurs neither in the goal nor in a hypothesis (syntactically)"
  let (fs, g1) ← g.revert deps (preserveOrder := true)
  let g2 ← atomize g1 v x.getId h.getId
  let (_, g3) ← g2.introNP fs.size
  replaceMainGoal [g3]

/-- `xopaque e as Y keeping h : P := pf`: the fact `h : P` (stated over `e`) is proved, then `e` becomes the
atom `Y` in the goal and in `h` by `xatom`, and the equation is dropped, so nothing (a tactic, the kernel) can see
`e` again. Use it BEFORE the stepped block for an address or offset term the steps will compute with. Built on
`atomize`, not `generalize`. -/
macro "xopaque " e:term " as " y:ident " keeping " h:ident " : " p:term " := " pf:term : tactic =>
  `(tactic| (have $h : $p := $pf; xatom $e as $y with hxopaque; clear hxopaque))

/-- `xunatom at h`: the atoms of `xatoms` back to their values in the hypothesis `h` (a memory or value fact,
never a goal that holds the stepped state). -/
elab "xunatom" " at " h:ident : tactic => withMainContext do
  for d in (← getLCtx) do
    let s := d.userName.toString
    if s.startsWith "hxv" then
      evalTactic (← `(tactic| try rw [← $(mkIdent d.userName):ident] at $h:ident))

end ConLecheX86.Prove.Kit
