module

public import X86WP.Loop.Cuts
public import X86WP.Tactic
public meta import Lean.Elab.Tactic

public meta section

open Lean Meta Elab Tactic

register_option x86wp.loop.litIndex : Bool := {
  defValue := false
  descr := "loop layer (w-loop): block indices as 'k + <literal>' (constant depth, for functions of hundreds of \
    blocks); off: the landed proofs' form 'k + b0.length + ..' (frozen)"
}

namespace X86WP.Loop.Tac

/-- A basic block of the function: the block constant, its index in the host, the proof that it sits there,
and its head label. -/
structure Blk where
  b : Expr
  idx : Expr
  hb : Expr
  head : Option Expr
  /-- The fall-through index `k + n'` (a literal offset) and the proof `idx + b.length = endIdx`. -/
  endIdx : Expr := default
  hend : Expr := default
  deriving Inhabited

/-- A string literal, after reduction. -/
def strLit? (e : Expr) : MetaM (Option String) := do
  let e ← instantiateMVars e
  if let .lit (.strVal s) := e then return some s
  let e ← whnf e
  if let .lit (.strVal s) := e then return some s
  return none

/-- A label term in normal form (`whnf`): a string literal, or a field of a label structure `ℓ.x` (the
label-parametric program data of S4), compared as terms. -/
def normLabel (e : Expr) : MetaM Expr := do
  whnf (← instantiateMVars e)

/-- A label for messages. -/
def labelStr (e : Expr) : MetaM String := do
  if let .lit (.strVal s) := e then return s
  if let .proj sn i x := e then
    let fields := getStructureFields (← getEnv) sn
    if h : i < fields.size then return s!"{← ppExpr x}.{fields[i]}"
  return toString (← ppExpr e)

/-- The head label of a block constant (unfolded once). -/
def headLabel? (b : Expr) : MetaM (Option Expr) := do
  let mut p ← whnfR b
  unless p.isAppOfArity ``List.cons 3 do
    match ← unfoldDefinition? p with
    | some q => p ← whnfR q
    | none => return none
  unless p.isAppOfArity ``List.cons 3 do return none
  let d ← whnfR (p.getArg! 1)
  unless d.isAppOfArity ``Kraken.Directive.label 3 do return none
  return some (← normLabel (d.getArg! 2))

/-- The fall-through index `k + b.length` of a block, in the form the region lemmas state it. -/
def fallKey (b k : Expr) : MetaM Expr := do
  let t ← inferType (mkApp2 (mkConst ``X86WP.Loop.fall_key) b k)
  return t.getArg! 1

/-- The number of directives of a block (its definition unfolded once, the list walked). -/
partial def blockLen (b : Expr) : MetaM Nat := do
  let mut p ← whnfR b
  unless p.isAppOfArity ``List.cons 3 || p.isAppOfArity ``List.nil 1 do
    if let some q ← unfoldDefinition? p then p ← whnfR q
  let mut n := 0
  repeat
    if p.isAppOfArity ``List.cons 3 then
      n := n + 1
      p ← whnfR (p.getArg! 2)
    else break
  unless p.isAppOfArity ``List.nil 1 do throwError "xrun: the block {b} is not a list of directives"
  return n

/-- The numeral `n : Nat`, as the elaborator writes it. -/
def natLitE (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) (mkRawNatLit n)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit n))

/-- `k0 + n` with `n` a literal: the index of a block. -/
def mkIdx (k0 : Expr) (n : Nat) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)) k0 (natLitE n)

/-- The blocks of `S` placed by `h : XInfixAt S (k0 + n)`, walking the append tree of `S` (either
nesting); returns where `S` ends, `k0 + n'`, with the proof `k0 + n + S.length = k0 + n'`. Every index is
`k0 + <literal>`: no term grows with the block number. The proof terms are built directly (`inst` the host
instance): constant work per block, plus the kernel's count of each block's length once. -/
partial def walk (inst k0 S h : Expr) (n : Nat) (out : Array Blk) : MetaM (Array Blk × Expr × Nat) := do
  let S' := S.consumeMData
  let k := mkIdx k0 n
  if S'.isAppOfArity ``HAppend.hAppend 6 then
    let A := S'.getArg! 4
    let B := S'.getArg! 5
    let hA := mkAppN (mkConst ``X86WP.infix_append_left) #[inst, A, B, k, h]
    let (out, heA, nA) ← walk inst k0 A hA n out
    let eA := mkIdx k0 nA
    let hB := mkAppN (mkConst ``X86WP.Loop.infix_right_at) #[inst, A, B, k, eA, h, heA]
    let (out, heB, nB) ← walk inst k0 B hB nA out
    let eB := mkIdx k0 nB
    let he := mkAppN (mkConst ``X86WP.Loop.len_app_at) #[A, B, k, eA, eB, heA, heB]
    return (out, he, nB)
  else
    let m ← blockLen S'
    let nEnd := n + m
    let mE := natLitE m
    let nE := natLitE n
    let nEndE := natLitE nEnd
    let lenS ← mkAppM ``List.length #[S']
    let hlen ← mkExpectedTypeHint (← mkEqRefl mE) (← mkEq lenS mE)
    let hsum ← mkExpectedTypeHint (← mkEqRefl nEndE) (← mkEq (← mkAdd nE mE) nEndE)
    let he := mkAppN (mkConst ``X86WP.Loop.end_lit) #[S', k0, nE, mE, nEndE, hlen, hsum]
    let hd ← headLabel? S'
    return (out.push { b := S', idx := k, hb := h, head := hd, endIdx := mkIdx k0 nEnd, hend := he },
      he, nEnd)

/-- The append tree of a function's code: `code` (or an abbreviation of it, or a constant naming another
code constant) unfolded until its head is `++`; a code of one block stays that block. -/
partial def codeSpine (code : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let e := code.consumeMData
  if e.isAppOfArity ``HAppend.hAppend 6 || fuel == 0 then return e
  match ← unfoldDefinition? e with
  | some q =>
    let q' ← whnfCore q
    if q'.isAppOfArity ``List.cons 3 || q'.isAppOfArity ``List.nil 1 then return e
    codeSpine q (fuel - 1)
  | none => return e

partial def walkOld (inst S h k : Expr) (out : Array Blk) : MetaM (Array Blk × Expr × Expr) := do
  let S' := S.consumeMData
  if S'.isAppOfArity ``HAppend.hAppend 6 then
    let A := S'.getArg! 4
    let B := S'.getArg! 5
    let hA := mkAppN (mkConst ``X86WP.infix_append_left) #[inst, A, B, k, h]
    let (out, heA, eA) ← walkOld inst A hA k out
    let hB := mkAppN (mkConst ``X86WP.Loop.infix_right_at) #[inst, A, B, k, eA, h, heA]
    let (out, heB, eB) ← walkOld inst B hB eA out
    let he := mkAppN (mkConst ``X86WP.Loop.len_app_at) #[A, B, k, eA, eB, heA, heB]
    return (out, he, eB)
  else
    let e ← fallKey S' k
    let he := mkApp2 (mkConst ``X86WP.Loop.fall_key) S' k
    return (out.push { b := S', idx := k, hb := h, head := ← headLabel? S', endIdx := e, hend := he }, he, e)

/-- The blocks of a function, indexed by their index expression and by their head label. -/
structure Blocks where
  arr : Array Blk
  byIdx : Std.HashMap Expr Nat
  byLabel : Std.HashMap Expr Nat

/-- The blocks of the function placed by `hk : XInfixAt code k` (`code` unfolded once). -/
def blocksOf (hk : Expr) : MetaM Blocks := do
  let ty ← instantiateMVars (← inferType hk)
  let ty ← whnfR ty
  unless ty.isAppOfArity ``X86WP.XInfixAt 3 do
    throwError "xrun: expected `XInfixAt code k`, got{indentExpr ty}"
  let code := ty.getArg! 1
  let lit := (← getOptions).getBool `x86wp.loop.litIndex false
  let body ← if lit then codeSpine code else
    match ← unfoldDefinition? code with
    | some q => pure q
    | none => pure code
  let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! 1 body)
  let h0 ← mkExpectedTypeHint hk ty'
  let inst := ty.getArg! 0
  let k0 := ty.getArg! 2
  let arr ← if lit then do
      let h0' := mkAppN (mkConst ``X86WP.Loop.infix_zero) #[inst, body, k0, h0]
      pure (← walk inst k0 body h0' 0 #[]).1
    else pure (← walkOld inst body h0 k0 #[]).1
  let mut byIdx := {}
  let mut byLabel := {}
  for j in [0:arr.size] do
    let bl := arr[j]!
    unless byIdx.contains bl.idx do byIdx := byIdx.insert bl.idx j
    if let some l := bl.head then
      unless byLabel.contains l do byLabel := byLabel.insert l j
  return { arr, byIdx, byLabel }

/-! ## The cut table -/

/-- The table `C` unfolded to `Cuts.mk lab pre mem meas`, through definitions over other tables (`T .. := cuts ..`,
w-g30), at most 8 unfoldings (or `C` itself, after `whnfCore`, if it does not reach `Cuts.mk`). -/
def unfoldTable (C : Expr) : MetaM Expr := do
  let C' ← whnfCore C
  let mut q := C'
  for _ in [0:8] do
    if q.isAppOfArity ``X86WP.Loop.Cuts.mk 5 then return q
    match ← unfoldDefinition? q with
    | some q' => q ← whnfCore q'
    | none => return C'
  return if q.isAppOfArity ``X86WP.Loop.Cuts.mk 5 then q else C'

/-- The index of a field of `Cuts`. -/
def fieldIdx? (fld : Name) : Option Nat :=
  if fld == ``X86WP.Loop.Cuts.lab then some 0
  else if fld == ``X86WP.Loop.Cuts.pre then some 1
  else if fld == ``X86WP.Loop.Cuts.mem then some 2
  else if fld == ``X86WP.Loop.Cuts.meas then some 3
  else none

/-- The field `fld` (`lab`, `pre`, `mem`, `meas`) of the unfolded table `C'` applied to `args`, reduced by
`whnfCore` (projection, beta, the match on the cut): the entry of one cut, not the whole table. -/
partial def tableEntry (C' : Expr) (fld : Name) (args : Array Expr) (fuel : Nat := 8) : MetaM Expr := do
  let some j := fieldIdx? fld | throwError "tableEntry: {fld} is not a field of Cuts"
  let r ← whnfCore (mkAppN (.proj ``X86WP.Loop.Cuts j C') args)
  if fuel > 0 then
    if let some f := r.getAppFn.constName? then
      if (fieldIdx? f).isSome && r.getAppNumArgs ≥ 3 then
        let C2 ← unfoldTable (r.getArg! 1)
        if C2.isAppOfArity ``X86WP.Loop.Cuts.mk 5 then
          return ← tableEntry C2 f r.getAppArgs[2:] (fuel - 1)
  return r

/-- The labels of the cuts of the table: the alternatives of the match in its `lab` field (or `lab` at
every constructor of the cut type), each in normal form (`normLabel`). -/
def cutLabels (C : Expr) : MetaM (Std.HashSet Expr) := do
  let Cty ← whnfR (← instantiateMVars (← inferType C))
  unless Cty.isAppOfArity ``X86WP.Loop.Cuts 1 do return {}
  let C' ← unfoldTable C
  let mut out : Std.HashSet Expr := {}
  let labF0 ← if C'.isAppOfArity ``X86WP.Loop.Cuts.mk 5 then whnfCore (C'.getArg! 1)
    else whnfCore (← mkAppM ``X86WP.Loop.Cuts.lab #[C])
  let mut labF1 := labF0
  for _ in [0:8] do
    if labF1.isLambda then break
    match ← unfoldDefinition? labF1 with
    | some q => labF1 ← whnfCore q
    | none => break
  let labF := labF1
  let fromMatch ← if !labF.isLambda then pure none else lambdaTelescope labF fun _ body => do
    let body ← whnfR body
    match ← matchMatcherApp? body with
    | some app =>
      let mut acc : Array Expr := #[]
      for alt in app.alts do
        let l? ← lambdaTelescope alt fun xs b => do
          let l ← normLabel b
          if xs.any (fun x => l.containsFVar x.fvarId!) then return none else return some l
        if let some l := l? then acc := acc.push l
      return some acc
    | none =>
      let l ← normLabel body
      if l.hasLooseBVars || l.isLambda then return none
      let ty ← whnfR (← inferType l)
      if ty.isConstOf ``String then return some #[l] else return none
  if let some ls := fromMatch then
    for l in ls do out := out.insert l
    return out
  let ι ← whnf (Cty.getArg! 0)
  let some indName := ι.getAppFn.constName? | return out
  let some (.inductInfo info) := (← getEnv).find? indName | return out
  let params := ι.getAppArgs
  for ctor in info.ctors do
    let cinfo ← getConstInfoCtor ctor
    let ctorE := mkAppN (mkConst ctor ι.getAppFn.constLevels!) params[:cinfo.numParams]
    let lab? ← forallTelescopeReducing (← inferType ctorE) fun xs _ => do
      let l ← normLabel (mkApp labF (mkAppN ctorE xs))
      if xs.any (fun x => l.containsFVar x.fvarId!) then return none else return some l
    if let some l := lab? then out := out.insert l
  return out

/-- `Cuts.Tgt C post n` inside an expression, if there is one. -/
def tgtOf? (e : Expr) : Option Expr :=
  (e.find? fun x => x.isAppOfArity ``X86WP.Loop.Cuts.Tgt 5)

/-- The table `C` of a target `Cuts.Tgt C post n`. -/
def tableOf? (e : Expr) : Option Expr :=
  (tgtOf? e).map fun t => t.getArg! 2

/-- Replace every entry `Cuts.pre C i s`, `Cuts.mem C i s`, `Cuts.meas C i s`, `Cuts.lab C i` in `e` (of the table
`C`, or of any table that unfolds to `Cuts.mk ..`) by its reduced form (the table unfolded once, `whnfCore`). -/
def reduceEntries (C : Expr) (e : Expr) : MetaM Expr := do
  let C' ← unfoldTable C
  let flds := [``X86WP.Loop.Cuts.pre, ``X86WP.Loop.Cuts.mem, ``X86WP.Loop.Cuts.meas, ``X86WP.Loop.Cuts.lab]
  Meta.transform e (pre := fun x => do
    let some f := x.getAppFn.constName? | return .continue
    unless flds.contains f do return .continue
    let args := x.getAppArgs
    unless args.size ≥ 3 do return .continue
    let T ← if args[1]! == C then pure C' else unfoldTable args[1]!
    unless T.isAppOfArity ``X86WP.Loop.Cuts.mk 5 do return .continue
    let r ← tableEntry T f args[2:]
    return .visit r)

/-- Reduce the table entries in the target and in the given hypotheses of `g` (a definitional change). -/
def reduceGoal (C : Expr) (g : MVarId) (hyps : Array FVarId := #[]) : MetaM MVarId := do
  let mut g := g
  for h in hyps do
    let ty ← instantiateMVars (← h.getType)
    let ty' ← reduceEntries C ty
    unless ty' == ty do g ← g.replaceLocalDeclDefEq h ty'
  let t ← instantiateMVars (← g.getType)
  let t' ← reduceEntries C t
  if t' == t then return g
  g.replaceTargetDefEq t'

/-! ## Following the control flow -/

/-- The label `l` of an address `Kraken.Labels.label! l`, in normal form. -/
def labelOfAddr? (a : Expr) : MetaM (Option Expr) := do
  let a ← instantiateMVars a
  if a.isAppOfArity ``Kraken.Labels.label! 2 then return some (← normLabel (a.getArg! 1))
  else return none

/-- `idx` of the fall-through `fun s' => Runs (Host.addrOf idx) s' T`. -/
def fallIdx? (Q : Expr) : Option Expr :=
  match Q.consumeMData with
  | .lam _ _ body _ =>
    let body := body.consumeMData
    if body.isAppOfArity ``X86WP.Runs 4 then
      let pc := body.getArg! 1
      if pc.isAppOfArity ``Host.addrOf 2 then some (pc.getArg! 1) else none
    else none
  | _ => none

/-- The most gotos `xrun` follows from one goal (a jump back to a block that is not a cut would
otherwise be stepped forever). -/
def xrunBudget : Nat := 256

/-- Run tactic syntax on a goal; return the goals it leaves. -/
def runTac (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic tac
  getGoals

inductive Next where
  | goto (bl : Blk) (viaExit : Bool)
  | toCut (bl : Blk)
  | stop

/-- The value of a Nat offset written as numerals, sums and lengths of blocks (`k + b0.length + b1.length`, as
a region entered by hand with `runs_of_wpS_cont` names its fall-through), with `k0` counted as 0. -/
partial def offsetOf? (k0 e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if e == k0 then return some 0
  if let some n := e.rawNatLit? then return some n
  if let some n ← (Meta.evalNat e).run then return some n
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let some a ← offsetOf? k0 (e.getArg! 4) | return none
    let some b ← offsetOf? k0 (e.getArg! 5) | return none
    return some (a + b)
  if e.isAppOfArity ``List.length 2 then
    let B ← codeSpine (e.getArg! 1)
    let rec blocks (x : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
      let x := x.consumeMData
      if x.isAppOfArity ``HAppend.hAppend 6 then blocks (x.getArg! 5) (← blocks (x.getArg! 4) acc)
      else return acc.push x
    let mut n := 0
    for b in ← blocks B #[] do n := n + (← blockLen b)
    return some n
  return none

/-- The block with the index `idx`: by the index table, else by the value of `idx`. -/
def blockAt? (bs : Blocks) (idx : Expr) : MetaM (Option Blk) := do
  if let some j := bs.byIdx[idx]? then return some bs.arr[j]!
  unless (← getOptions).getBool `x86wp.loop.litIndex false do
    for bl in bs.arr do
      if ← withReducible (isDefEq bl.idx idx) then return some bl
    return none
  if let some bl0 := bs.arr[0]? then
    let k0 := bl0.idx.getArg! 4
    try
      if let some n ← offsetOf? k0 idx then
        if let some j := bs.byIdx[mkIdx k0 n]? then return some bs.arr[j]!
    catch _ => pure ()
  return none

/-- What to do with a goal left by `xstep`. -/
def classify (bs : Blocks) (cuts : Std.HashSet Expr) (g : MVarId) : MetaM Next := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``X86WP.wpS 6 then
    let p ← whnfR (t.getArg! 1)
    unless p.isAppOfArity ``List.nil 1 do return .stop
    let some idx := fallIdx? (t.getArg! 2) | return .stop
    let some bl ← blockAt? bs idx | return .stop
    if let some l := bl.head then
      if cuts.contains l then return .toCut bl
    return .goto bl false
  if t.isAppOfArity ``X86WP.ExitS 4 then
    let some l ← labelOfAddr? (t.getArg! 1) | return .stop
    if cuts.contains l then return .stop
    if let some j := bs.byLabel[l]? then return .goto bs.arr[j]! true
    return .stop
  return .stop

/-- A hypothesis read as an equation or a disequation `a = b` / `a ≠ b` (`(a == b) = true/false`,
`(a != b) = true/false`, `a = b`, `¬ a = b`, `a ≠ b`), structurally, without unfolding anything. -/
def condOf? (t : Expr) : Option (Bool × Expr × Expr) :=
  let t := t.consumeMData
  if t.isAppOfArity ``Ne 3 then some (false, t.getArg! 1, t.getArg! 2)
  else if t.isAppOfArity ``Not 1 then
    let u := (t.getArg! 0).consumeMData
    if u.isAppOfArity ``Eq 3 then some (false, u.getArg! 1, u.getArg! 2) else none
  else if t.isAppOfArity ``Eq 3 then
    let l := (t.getArg! 1).consumeMData
    let r := (t.getArg! 2).consumeMData
    let isTrue := r.isConstOf ``Bool.true
    let isFalse := r.isConstOf ``Bool.false
    if (isTrue || isFalse) && l.isAppOfArity ``BEq.beq 4 then
      some (isTrue, l.getArg! 2, l.getArg! 3)
    else if (isTrue || isFalse) && l.isAppOfArity ``bne 4 then
      some (isFalse, l.getArg! 2, l.getArg! 3)
    else some (true, t.getArg! 1, t.getArg! 2)
  else none

def pruneOld (g : MVarId) : TacticM (Option Bool) := do
  let saved ← saveState
  tryCatchRuntimeEx (do
    setGoals [g]
    evalTactic (← `(tactic| (
      try simp only [bne_iff_ne, beq_iff_eq, ne_eq, beq_eq_false_iff_ne, Bool.not_eq_true] at *
      contradiction)))
    if (← getGoals).isEmpty then return some true
    saved.restore; return some false)
    (fun e => do
      saved.restore
      if e.isRuntime then return none else return some false)

def pruneStruct (g : MVarId) : TacticM Bool := g.withContext do
  let mut eqs : Array (FVarId × Expr × Expr) := #[]
  let mut nes : Array (FVarId × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (isEq, a, b) := condOf? ty then
      if isEq then eqs := eqs.push (d.fvarId, a, b) else nes := nes.push (d.fvarId, a, b)
  let sameR (x y : Expr) : MetaM Bool := do
    if x == y then return true
    withReducibleAndInstances (withNewMCtxDepth (isDefEq x y))
  let sameD (x y : Expr) : MetaM Bool := do
    if ← sameR x y then return true
    try withDefault (withNewMCtxDepth (isDefEq x y)) catch _ => return false
  let closeWith (stx : TSyntax `tactic) (hs : List (FVarId × Name)) : TacticM Bool := do
    let saved ← saveState
    try
      let mut g' := g
      for (h, n) in hs do g' ← g'.rename h n
      setGoals [g']
      Term.withoutErrToSorry (withoutRecover (evalTactic stx))
      if (← getGoals).isEmpty && !(← instantiateMVars (.mvar g)).hasSorry then return true
      saved.restore; return false
    catch _ =>
      saved.restore; return false
  let i1 := mkIdent `xrun_h1
  let i2 := mkIdent `xrun_h2
  let norm ← `(tactic| try simp only [bne_iff_ne, beq_iff_eq, ne_eq, beq_eq_false_iff_ne, Bool.not_eq_true] at $i1:ident $i2:ident)
  for (h1, a, b) in eqs do
    for (h2, c, d) in nes do
      let m := (← (sameR a c <&&> sameD b d)) || (← (sameR b d <&&> sameD a c)) ||
        (← (sameR a d <&&> sameD b c)) || (← (sameR b c <&&> sameD a d))
      if m then
        if ← closeWith (← `(tactic| ($norm:tactic; all_goals first | exact absurd $i1 $i2 |
            exact absurd ($i1).symm $i2))) [(h1, `xrun_h1), (h2, `xrun_h2)]
        then return true
  let i1s := mkIdent `xrun_h1
  let norm1 ← `(tactic| try simp only [bne_iff_ne, beq_iff_eq, ne_eq, beq_eq_false_iff_ne, Bool.not_eq_true] at $i1s:ident)
  for (h, a, b) in nes do
    if ← sameD a b then
      if ← closeWith (← `(tactic| ($norm1:tactic; all_goals exact absurd rfl $i1s)))
          [(h, `xrun_h1)] then return true
  for (h, a, b) in eqs ++ nes do
    if a.hasFVar || b.hasFVar || a.hasMVar || b.hasMVar then continue
    if a.approxDepth.toNat > 12 || b.approxDepth.toNat > 12 then continue
    let ty ← whnfR (← inferType a)
    unless ty.isAppOfArity ``BitVec 1 || ty.isConstOf ``Nat || ty.isConstOf ``Bool do continue
    if ← closeWith (← `(tactic| ($norm1:tactic; all_goals exact absurd $i1s (by decide))))
        [(h, `xrun_h1)] then return true
  return false

def prune (g : MVarId) : TacticM Bool := do
  match ← pruneOld g with
  | some r => return r
  | none => pruneStruct g

/-- Step and follow the control flow of the function, as `xrun`. -/
partial def runAll (hk : Expr) (gs : List MVarId) (extra : Array Expr := #[]) : TacticM (List MVarId) := do
  let bs ← blocksOf hk
  let mut cuts := {}
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    if let some C := tableOf? t then
      cuts ← g.withContext (cutLabels C)
      break
  for l in extra do cuts := cuts.insert l
  let ctx ← X86WP.Tac.mkNormCtx
  let rec go (fuel : Nat) (gs : List MVarId) (acc0 : Array MVarId) : TacticM (Array MVarId) := do
    match gs with
    | [] => return acc0
    | g :: rest =>
      if ← g.isAssigned then return ← go fuel rest acc0
      let g ← do
        let t ← instantiateMVars (← g.getType)
        if t.isMData then g.replaceTargetDefEq t.consumeMData else pure g
      let stepped ← try X86WP.Tac.run ctx 10000 [g]
        catch e =>
          logWarning m!"xrun: xstep failed on a goal, left as it was: {e.toMessageData}"
          pure [g]
      let stepped ← do
        if !(← g.isAssigned) then
          pure (if stepped.contains g then stepped else stepped ++ [g])
        else
          let open_ ← getMVarsNoDelayed (← instantiateMVars (.mvar g))
          let mut extra := #[]
          for mv in open_ do
            if stepped.contains mv || (← mv.isAssigned) then continue
            if ← isProp (← mv.getType) then extra := extra.push mv
          pure (stepped ++ extra.toList)
      let mut todo := #[]
      let mut acc := acc0
      for g' in stepped do
        if ← prune g' then continue
        match ← classify bs cuts g' with
        | .stop => acc := acc.push g'
        | .toCut bl =>
          let hb ← Term.exprToSyntax bl.hb
          let gs' ← runTac g' (← `(tactic|
            refine X86WP.Loop.nil_exit (X86WP.Loop.label_head $hb rfl) ?_))
          acc := acc ++ gs'.toArray
        | .goto bl viaExit =>
          if fuel == 0 then
            logWarning m!"xrun: more than {xrunBudget} gotos from one goal (a loop without a cut at its head?); stopped"
            acc := acc.push g'
          else
            let hb ← Term.exprToSyntax bl.hb
            let he ← Term.exprToSyntax bl.hend
            let gs' ← if viaExit then
                runTac g' (← `(tactic|
                  refine X86WP.Loop.exit_goto_at $hb (X86WP.Loop.label_head $hb rfl) $he ?_))
              else runTac g' (← `(tactic| refine X86WP.Loop.nil_goto_at $hb $he ?_))
            todo := todo ++ gs'.toArray
      let acc' ← go (fuel - 1) todo.toList acc
      go fuel rest acc'
  let out ← go xrunBudget gs #[]
  return out.toList

end X86WP.Loop.Tac

open X86WP.Loop.Tac in
/-- `xrun hk`: step every goal with `xstep` and follow the function's control flow (fall-throughs and jumps
to blocks that are not cuts); stop at exits to cuts, at exits out of the function and where `xstep` stops. -/
elab "xrun " hk:term : tactic => withMainContext do
  let hk ← Term.elabTerm hk none
  let gs ← getGoals
  let out ← runAll hk gs
  setGoals out

open X86WP.Loop.Tac in
/-- `xrun hk stops T` / `xrun hk stops ["l1", ...]`: `xrun`, stopping also at the labels of the table `T` (an
outer table, for a region of an inner one: w-g63) or at the listed labels: a jump there is left as its `ExitS`
goal, a fall-through into such a block as the `ExitS` at its label. -/
elab "xrun " hk:term:max " stops " st:term:max : tactic => withMainContext do
  let hk ← Term.elabTerm hk none
  let stE ← instantiateMVars (← Term.elabTerm st none)
  Term.synthesizeSyntheticMVarsNoPostponing
  let stE ← instantiateMVars stE
  let ty ← whnfR (← inferType stE)
  let extra ← if ty.isAppOfArity ``X86WP.Loop.Cuts 1 then do
      pure (← cutLabels stE).toArray
    else do
      let mut out := #[]
      let mut p ← whnf stE
      repeat
        if p.isAppOfArity ``List.cons 3 then
          out := out.push (← normLabel (p.getArg! 1))
          p ← whnf (p.getArg! 2)
        else break
      pure out
  let gs ← getGoals
  let out ← runAll hk gs extra
  setGoals out

open X86WP.Loop.Tac in
/-- `xenter hk` on `C.Region post i`: introduce `s hpre m hmem` (the cut's entries reduced in `hpre`, `hmem`)
and enter the block of the cut's label. -/
elab "xenter " hk:term : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``X86WP.Loop.Cuts.Region 5 do
    throwError "xenter: the goal is not `Cuts.Region C post i`{indentExpr t}"
  let C := t.getArg! 2
  let i := t.getArg! 4
  let C' ← unfoldTable C
  let l ← normLabel (← tableEntry C' ``X86WP.Loop.Cuts.lab #[i])
  let bs ← blocksOf hkE
  let some j := bs.byLabel[l]? |
    throwError "xenter: no block of the function starts with the label {← labelStr l}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let s := mkIdent `s; let hpre := mkIdent `hpre; let m := mkIdent `m; let hmem := mkIdent `hmem
  evalTactic (← `(tactic| intro $s $hpre $m $hmem))
  let g ← getMainGoal
  let g ← g.withContext do
    let lctx ← getLCtx
    let some dpre := lctx.findFromUserName? `hpre | return g
    let some dmem := lctx.findFromUserName? `hmem | return g
    let g ← reduceGoal C g #[dpre.fvarId, dmem.fvarId]
    g.withContext do
      let some dmem := (← getLCtx).findFromUserName? `hmem | return g
      let ctx ← X86WP.Tac.mkNormCtx
      let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars dmem.type)
      match ← applySimpResultToLocalDecl g dmem.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
      | some (_, g') => return g'
      | none => return g
  replaceMainGoal [g]
  let he ← Term.exprToSyntax bl.hend
  evalTactic (← `(tactic|
    refine X86WP.Loop.region_enter_at $hb (X86WP.Loop.label_head $hb rfl) $he $hmem ?_))

/-- `xregion hk`: `xenter hk` then `xrun hk`. -/
macro "xregion " hk:term : tactic => `(tactic| (xenter $hk; xrun $hk))

open X86WP.Loop.Tac in
/-- `xcut j` on an exit `ExitS (fun a s' => Runs a s' (C.Tgt post n)) (label! l) s M` at the label of the cut
`j`: goals left (with `m`, `hm : M m` introduced): the cut's register facts, its memory, its measure; the
cut's entries of the table are reduced in them and the state's record projections too. -/
elab "xcut " j:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some C := tableOf? t | throwError "xcut: the goal names no cut table (`Cuts.Tgt C post n`)"
  let Cs ← Term.exprToSyntax C
  let m := mkIdent `m; let hm := mkIdent `hm
  evalTactic (← `(tactic|
    refine X86WP.Loop.exit_cut (C := $Cs) $j rfl (fun $m $hm => ⟨?pre, ?mem, ?meas⟩)))
  let gs ← getGoals
  let ctx ← X86WP.Tac.mkNormCtx
  let mut out := #[]
  for g' in gs do
    let g'' ← g'.withContext (reduceGoal C g')
    setGoals [g'']
    evalTactic (← `(tactic| try dsimp only))
    for g3 in ← getGoals do
      match ← g3.withContext (X86WP.Tac.normTarget ctx g3) with
      | some g4 => out := out.push g4
      | none => pure ()
  setGoals out.toList

/-- `xend` on an exit `ExitS (fun a s' => Runs a s' (C.Tgt post n)) a s M`: `post` at the exit, for every
memory `m` with `hm : M m` (the state's record projections reduced). -/
macro "xend" : tactic =>
  `(tactic| (refine X86WP.Loop.exit_end (fun $(mkIdent `m) $(mkIdent `hm) => ?_); try dsimp only))

open X86WP.Tac in
/-- `xnorm_at h`: normalise the hypothesis `h` with `xstep`'s normaliser (offsets folded, record reads), e.g.
after splitting a stack region, so that it meets an assertion `xcut` normalised. -/
elab "xnorm_at " h:ident : tactic => withMainContext do
  let ctx ← mkNormCtx
  let g ← getMainGoal
  let some d := (← getLCtx).findFromUserName? h.getId | throwError "xnorm_at: no hypothesis {h.getId}"
  let ty ← instantiateMVars d.type
  let (ty', p?) ← normExpr ctx ty
  match ← applySimpResultToLocalDecl g d.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
  | some (_, g') => replaceMainGoal [g']
  | none => replaceMainGoal []

open X86WP.Tac in
/-- `xnormt`: normalise the goal's target with `xstep`'s normaliser (offsets folded, record reads). -/
elab "xnormt" : tactic => withMainContext do
  let ctx ← mkNormCtx
  let g ← getMainGoal
  match ← normTarget ctx g with
  | some g' => replaceMainGoal [g']
  | none => replaceMainGoal []
