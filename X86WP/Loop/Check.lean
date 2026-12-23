module

public import X86WP.Loop.Tactic
public meta import Lean.Elab.Command

open Kraken.X64

public meta section

open Lean Meta Elab Command

namespace X86WP.Loop.Check

/-- How a block ends. -/
structure BInfo where
  name : String
  head : Option Expr
  size : Nat
  /-- Labels jumped to (conditional or not), in order. -/
  jumps : Array Expr := #[]
  /-- Falls through into the next block. -/
  falls : Bool := true
  /-- Ends out of the function: `ret`, indirect jump. -/
  ends : Array String := #[]
  deriving Inhabited

/-- The label of `ConstExpr.label l` inside `e`, in normal form. -/
def constLabel? (e : Expr) : MetaM (Option Expr) := do
  match e.find? (fun x => x.isAppOfArity ``ConstExpr.label 1) with
  | some x => return some (← X86WP.Loop.Tac.normLabel (x.getArg! 0))
  | none => return none

/-- The directives of a block constant, as a list. -/
partial def directives (b : Expr) : MetaM (Array Expr) := do
  let mut p ← whnfR b
  unless p.isAppOfArity ``List.cons 3 || p.isAppOfArity ``List.nil 1 do
    if let some q ← unfoldDefinition? p then p ← whnfR q
  let mut out := #[]
  repeat
    if p.isAppOfArity ``List.cons 3 then
      out := out.push (← whnfR (p.getArg! 1))
      p ← whnfR (p.getArg! 2)
    else break
  return out

/-- Read one block. -/
def readBlock (b : Expr) : MetaM BInfo := do
  let ds ← directives b
  let name := toString (b.constName?.getD `block)
  let mut info : BInfo := { name, head := none, size := 0 }
  let mut first := true
  for d in ds do
    if d.isAppOfArity ``Kraken.Directive.label 3 then
      if first then info := { info with head := some (← X86WP.Loop.Tac.normLabel (d.getArg! 2)) }
      first := false
      continue
    first := false
    unless d.isAppOfArity ``Kraken.Directive.instr 3 do continue
    info := { info with size := info.size + 1 }
    let i ← whnfR (d.getArg! 2)
    unless i.isAppOf ``Instr.regular do continue
    let op ← whnfR (i.getArg! 2)
    let some opn := op.getAppFn.constName? | continue
    if opn == ``Operation.jcc then
      let l ← X86WP.Loop.Tac.normLabel (op.getArg! 2)
      info := { info with jumps := info.jumps.push l }
    else if opn == ``Operation.jmp then
      let tgt ← whnfR (op.getArg! 1)
      if tgt.isAppOf ``RelRegOrMem.rel then
        if let some l ← constLabel? tgt then info := { info with jumps := info.jumps.push l, falls := false }
      else
        info := { info with ends := info.ends.push "indirect jmp", falls := false }
    else if opn == ``Operation.ret then
      info := { info with ends := info.ends.push "ret", falls := false }
  return info

/-- The block constants of `code`, in order (the append tree, either nesting). -/
partial def blockConsts (e : Expr) (out : Array Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let out ← blockConsts (e.getArg! 4) out
    blockConsts (e.getArg! 5) out
  else return out.push e

/-- The report of `#xcuts`. -/
def report (code : Expr) (cutLabels : Array Expr) : MetaM MessageData := do
  let body ← X86WP.Loop.Tac.codeSpine code
  let bs ← blockConsts body #[]
  let infos ← bs.mapM readBlock
  let n := infos.size
  let mut byLabel : Std.HashMap Expr Nat := {}
  for j in [0:n] do
    if let some l := infos[j]!.head then byLabel := byLabel.insert l j
  let mut errs : Array MessageData := #[]
  let mut cutIdx : Array Nat := #[]
  for l in cutLabels do
    match byLabel[l]? with
    | some j => cutIdx := cutIdx.push j
    | none => errs := errs.push m!"cut label {← X86WP.Loop.Tac.labelStr l}: no block starts with it"
  let isCut (j : Nat) := cutIdx.contains j
  let mut jumpNames : Std.HashMap Expr String := {}
  for bi in infos do
    for l in bi.jumps do
      unless jumpNames.contains l do jumpNames := jumpNames.insert l (← X86WP.Loop.Tac.labelStr l)
  let mut headNames : Array String := #[]
  for bi in infos do
    headNames := headNames.push (← match bi.head with
      | some l => X86WP.Loop.Tac.labelStr l
      | none => pure bi.name)
  let succs (j : Nat) : Array (Option Nat × String) := Id.run do
    let bi := infos[j]!
    let mut out := #[]
    for l in bi.jumps do out := out.push (byLabel[l]?, jumpNames[l]?.getD "?")
    if bi.falls then
      if j + 1 < n then out := out.push (some (j + 1), "fall-through")
      else out := out.push (none, "falls off the end")
    return out
  let mut lines : Array MessageData := #[]
  let mut reached : Std.HashSet Nat := {}
  let mut totalSteps := 0
  for c in cutIdx do
    let mut visited : Std.HashSet Nat := {}
    let mut stack := #[c]
    let mut cutsHit : Std.HashSet String := {}
    let mut exits : Std.HashSet String := {}
    while h : stack.size > 0 do
      let j := stack.back
      stack := stack.pop
      if visited.contains j then continue
      visited := visited.insert j
      for e in infos[j]!.ends do exits := exits.insert e
      for (t?, l) in succs j do
        match t? with
        | none => exits := exits.insert s!"to {l}"
        | some t =>
          if isCut t then cutsHit := cutsHit.insert headNames[t]!
          else stack := stack.push t
    for j in visited.toList do reached := reached.insert j
    let mut colour : Std.HashMap Nat Nat := {}
    let mut cycle : Option String := none
    let mut work : Array (Nat × Bool) := #[(c, false)]
    while h : work.size > 0 do
      let (j, post) := work.back
      work := work.pop
      if post then colour := colour.insert j 2; continue
      match colour[j]? with
      | some 2 => continue
      | some 1 => continue
      | _ => pure ()
      colour := colour.insert j 1
      work := work.push (j, true)
      for (t?, _) in succs j do
        if let some t := t? then
          if isCut t then continue
          match colour[t]? with
          | some 1 => cycle := some headNames[t]!
          | some 2 => pure ()
          | _ => work := work.push (t, false)
    let mut steps : Std.HashMap Nat Nat := {}
    if cycle.isNone then
      let order := visited.toList.toArray
      for _ in [0:order.size + 1] do
        for j in order do
          let mut s := infos[j]!.size
          for (t?, _) in succs j do
            if let some t := t? then
              unless isCut t do s := s + (steps[t]?.getD 0)
          steps := steps.insert j s
    let mut paths : Std.HashMap Nat Nat := {}
    if cycle.isNone then
      let order := visited.toList.toArray
      for _ in [0:order.size + 1] do
        let mut p : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert c 1
        for j in order do
          for (t?, _) in succs j do
            if let some t := t? then
              unless isCut t do p := p.insert t ((p[t]?.getD 0) + (paths[j]?.getD (if j == c then 1 else 0)))
        paths := p
    let joins := (visited.toList.filter fun j => (paths[j]?.getD 0) ≥ 3 && infos[j]!.size > 0).map
      fun j => s!"{headNames[j]!} ({paths[j]?.getD 0} paths)"
    let insns := visited.toList.foldl (fun a j => a + infos[j]!.size) 0
    let stepped := steps[c]?.getD 0
    totalSteps := totalSteps + stepped
    let lab := headNames[c]!
    match cycle with
    | some l => errs := errs.push m!"cut {lab}: its region has a cycle through {l} that passes no cut"
    | none => pure ()
    let joinsM : MessageData := if joins.isEmpty then m!"" else m!"; stepped 3 times or more: {joins}"
    lines := lines.push m!"cut {lab}: {visited.size} blocks, {insns} instructions, xrun steps {stepped}; \
      to cuts {cutsHit.toList}; exits {exits.toList}{joinsM}"
  let unreached := (List.range n).filter (fun j => !reached.contains j && infos[j]!.size > 0)
  let total := infos.foldl (fun a b => a + b.size) 0
  let head := m!"{n} blocks, {total} instructions, {cutIdx.size} cuts; xrun steps {totalSteps} instructions \
    over all regions"
  let errsM : MessageData := if errs.isEmpty then m!"no errors" else MessageData.joinSep errs.toList m!"\n"
  let unr : MessageData := if unreached.isEmpty then m!"every block with instructions is in a region"
    else m!"blocks no cut reaches: {unreached.map fun j => headNames[j]!}"
  return m!"{head}\n{errsM}\n{MessageData.joinSep lines.toList m!"\n"}\n{unr}"

end X86WP.Loop.Check

open X86WP.Loop.Check in
/-- `#xcuts code tbl` / `#xcuts code ["l1", ...]`: is the cut table accepted (every label a block head, every
cycle cut), and what does each region cost (`X86WP.Loop.Check`). -/
elab "#xcuts " code:term:max tbl:term : command => runTermElabM fun _ => do
  let codeE ← Term.elabTerm code none
  let tblE ← Term.elabTerm tbl none
  Term.synthesizeSyntheticMVarsNoPostponing
  let tblE ← instantiateMVars tblE
  let ty ← whnfR (← inferType tblE)
  let labels ← if ty.isAppOfArity ``X86WP.Loop.Cuts 1 then do
      pure (← X86WP.Loop.Tac.cutLabels tblE).toArray
    else do
      let e ← whnf tblE
      let mut out := #[]
      let mut p := e
      repeat
        if p.isAppOfArity ``List.cons 3 then
          out := out.push (← X86WP.Loop.Tac.normLabel (p.getArg! 1))
          p ← whnf (p.getArg! 2)
        else break
      pure out
  logInfo (← report codeE labels)
