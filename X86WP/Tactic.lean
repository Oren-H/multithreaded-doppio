module

public import X86WP.Rules.Int
public import X86WP.Cond
public import X86WP.Fold
public import X86WP.Rules.Call
public import X86WP.Stack
public import X86WP.OperandAvx
public import Kraken.Layout
public import X86WP.Heap.Laws
public import X86WP.Heap.Pick
public import X86WP.Mech.RulesHeap
public import X86WP.Mech.AddrDisp
public import X86WP.Heap.Bridge
public import X86WP.Rules.Int2
public import X86WP.Rules.Div

public meta import Lean.Elab.Tactic
public meta import X86WP.Attr

public meta section

open Lean Meta Elab Tactic

initialize registerTraceClass `X86WP.xstep

namespace X86WP.Tac

/-- Run `x`; if it fails or returns `false`, restore the state and return `false`. -/
def attempt (x : MetaM Bool) : MetaM Bool := do
  let s ← saveState
  tryCatchRuntimeEx (do
      if ← x then return true
      s.restore; return false)
    (fun e => do
      if e.isMaxHeartbeat then throw e
      s.restore; return false)

/-- Apply the constant `n` to `g`. -/
def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  let c ← mkConstWithFreshMVarLevels n
  g.apply c (cfg := { synthAssignedInstances := false, allowSynthFailures := true })

/-- The side-goal kinds and the lemmas that close them, tried in order. -/
def rdLemmas : List Name :=
  [``X86WP.RdM.reg64, ``X86WP.RdM.reg32, ``X86WP.RdM.reg16, ``X86WP.RdM.reg8, ``X86WP.RdM.mem]
def opRdLemmas : List Name := [``X86WP.OpRdM.imm, ``X86WP.OpRdM.rm]
def wrLemmas : List Name :=
  [``X86WP.WrM.reg64, ``X86WP.WrM.reg32, ``X86WP.WrM.reg16, ``X86WP.WrM.reg8,
   ``X86WP.WrM.mem]
def addrLemmas : List Name :=
  [``X86WP.AddrEq.base_disp, ``X86WP.AddrEq.base_idx_disp, ``X86WP.AddrEq.idx_disp,
   ``X86WP.AddrEq.rip_label, ``X86WP.AddrEq.rip_label_add, ``X86WP.Mech.AddrEq_disp]
def memRdLemmas : List Name :=
  [``X86WP.MemRd.of_cell,
   ``X86WP.Heap.MemRd.of_pts64, ``X86WP.Heap.MemRd.of_pts32, ``X86WP.Heap.MemRd.of_pts16,
   ``X86WP.Heap.MemRd.of_pts8, ``X86WP.Heap.MemRd.of_pts64RO, ``X86WP.Heap.MemRd.of_pts32RO,
   ``X86WP.Heap.MemRd.of_pts16RO, ``X86WP.Heap.MemRd.of_pts8RO,
   ``X86WP.Heap.MemRd.of_ptsW, ``X86WP.Heap.MemRd.of_ptsWRO]
/-- Register reads stated as equations (`hd : s.regs.get dst = d` of `cmovcc`, `xchg`, `mul`). -/
def regEqLemmas : List Name :=
  [``X86WP.get_low64, ``X86WP.get_low32, ``X86WP.get_low16, ``X86WP.get_low8]
def memWrLemmas : List Name :=
  [``X86WP.MemWr.of_cell, ``X86WP.MemWr.of_owned, ``X86WP.MemWr.of_reserve,
   ``X86WP.Heap.MemWr.of_pts64, ``X86WP.Heap.MemWr.of_pts32, ``X86WP.Heap.MemWr.of_pts16,
   ``X86WP.Heap.MemWr.of_pts8, ``X86WP.Heap.MemWr.of_region64, ``X86WP.Heap.MemWr.of_region32,
   ``X86WP.Heap.MemWr.of_region16, ``X86WP.Heap.MemWr.of_region8,
   ``X86WP.Heap.MemWr.of_ptsW, ``X86WP.Heap.MemWr.of_region, ``X86WP.MemWr.of_grant_top]
/-- Picks in the heap layer: `P ⊢ X ∗ F`. -/
def hpickLemmas : List Name :=
  [``X86WP.Heap.hpick_lhere, ``X86WP.Heap.hpick_rhere, ``X86WP.Heap.hpick_left,
   ``X86WP.Heap.hpick_right, ``X86WP.Heap.hpick_one]
def pickLemmas : List Name :=
  [``X86WP.pick_lhere, ``X86WP.pick_rhere, ``X86WP.pick_left, ``X86WP.pick_right, ``X86WP.pick_one]

/-- `∀ m, Q m → P m` by cancelling the factors of `P` one by one against `Q` (picks at reducible and
instance transparency), `Owned` factors also from cells, `emp` dropped. -/
partial def entail (g : MVarId) : MetaM Bool := withReducibleAndInstances do
  let g ← do
    let ctx ← Simp.mkContext (config := {})
      (simpTheorems := #[← ({} : SimpTheorems).addConst ``Std.ExtHashMap.emp_sep >>=
        (·.addConst ``Std.ExtHashMap.sep_emp)])
    match (← simpTarget g ctx (mayCloseGoal := false)).1 with
    | some g' => pure g'
    | none => return true
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let .forallE _ _ body _ := t | return false
  let .forallE _ _ P _ := body | return false
  let P := P.consumeMData
  let hd := P.getAppFn.constName?
  if ← attempt (do let _ ← applyConst g ``X86WP.ent_refl; return true) then return true
  for n in [``X86WP.ent_emp_l, ``X86WP.ent_emp_r] do
    if ← attempt (do
        match ← applyConst g n with
        | [g'] => entail g'
        | _ => return false) then return true
  if hd == some ``Std.ExtHashMap.sep then
    let args := P.getAppArgs
    let A := args[args.size - 3]!
    if A.getAppFn.constName? == some ``Std.ExtHashMap.sep then
      return ← attempt (do
        match ← applyConst g ``X86WP.ent_assoc with
        | [g'] => entail g'
        | _ => return false)
    let gs ← applyConst g ``X86WP.ent_step
    let some g1 := gs.find? (fun _ => true) | return false
    let rest := gs.drop 1
    let picked ← attempt (pickSearch g1) <||> attempt (pickOwned g1)
    unless picked do return false
    for g' in rest do
      unless ← g'.isAssigned do
        let ty := (← instantiateMVars (← g'.getType)).consumeMData
        if ← isProp ty then
          unless ← entail g' do return false
    return true
  attempt (do
    match ← applyConst g ``X86WP.ent_leaf with
    | [g'] => pickSearch g' <||> pickOwned g'
    | _ => return false)
where
  pickOwned (g : MVarId) : MetaM Bool := do
    let gs ← applyConst g ``X86WP.pick_owned_cell
    let props ← gs.filterM fun g' => do isProp (← g'.getType)
    match props with
    | [h, hn] => do
      unless ← pickSearch h do return false
      attempt (do hn.refl; return true)
    | _ => return false
  pickSearch (g : MVarId) : MetaM Bool := do
    for n in pickLemmas do
      if ← attempt (do
          let gs ← applyConst g n
          gs.allM fun g' => do
            if ← g'.isAssigned then return true
            if !(← isProp (← g'.getType)) then return true
            pickSearch g') then return true
    return false

/-! ## Folding constant offsets -/

partial def int64Lit? (e : Expr) : MetaM (Option Int) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``OfNat.ofNat 3 then
    match (e.getArg! 1).rawNatLit? with
    | some k => return some (Int.ofNat k)
    | none => return none
  if e.isAppOfArity ``Neg.neg 3 then
    match ← int64Lit? (e.getArg! 2) with
    | some i => return some (-i)
    | none => return none
  return none

/-- A `BitVec` literal (also `Int64.toBitVec` of an `Int64` literal): width and value. -/
def bvLit? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  match ← getBitVecValue? e with
  | some ⟨n, v⟩ => return some (n, v.toNat)
  | none =>
    if e.isAppOfArity ``Int64.toBitVec 1 then
      match ← int64Lit? e.appArg! with
      | some i => return some (64, (i % (2 ^ 64 : Int)).toNat)
      | none => return none
    return none

def mkBV (nE : Expr) (v : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) nE (mkNatLit v)

def isCanonBV (e : Expr) : Bool :=
  e.isAppOfArity ``BitVec.ofNat 2 && (e.getArg! 1).isAppOfArity ``OfNat.ofNat 3

/-- `rhs` for `lhs` by `rfl`, its type ascribed: the kernel checks it on literals only. -/
def reflHint (lhs rhs : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)

def addSub? (e : Expr) : Option (Bool × Expr × Expr) :=
  if e.isAppOfArity ``HAdd.hAdd 6 then some (true, e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``HSub.hSub 6 then some (false, e.getArg! 4, e.getArg! 5)
  else none

/-- The canonical `x + c` / `x - c` / `x` of `x ± b`, `b` a literal of value `vb` and width `n`. -/
def canon (nE : Expr) (n : Nat) (isAdd : Bool) (x b : Expr) (vb : Nat) :
    MetaM (Option (Expr × Expr)) := do
  let e ← if isAdd then mkAppM ``HAdd.hAdd #[x, b] else mkAppM ``HSub.hSub #[x, b]
  if vb == 0 then
    let h ← reflHint b (mkBV nE 0)
    let p ← mkAppM (if isAdd then ``X86WP.Fold.add_zero_fold else ``X86WP.Fold.sub_zero_fold) #[x, b, h]
    return some (x, p)
  if vb > 2 ^ (n - 1) || (!isAdd && vb == 2 ^ (n - 1)) then
    let c := mkBV nE (2 ^ n - vb)
    let h ← reflHint (← mkAppM ``Neg.neg #[b]) c
    let p ← mkAppM (if isAdd then ``X86WP.Fold.add_neg_fold else ``X86WP.Fold.sub_neg_fold) #[x, b, c, h]
    let r ← if isAdd then mkAppM ``HSub.hSub #[x, c] else mkAppM ``HAdd.hAdd #[x, c]
    return some (r, p)
  if !isCanonBV b then
    let c := mkBV nE vb
    let r ← if isAdd then mkAppM ``HAdd.hAdd #[x, c] else mkAppM ``HSub.hSub #[x, c]
    return some (r, ← reflHint e r)
  return none

def foldProc : Simp.Simproc := fun e => do
  try
    let some (isAdd, x, b) := addSub? e | return .continue
    let ty ← whnfD (← instantiateMVars (← inferType e))
    unless ty.isAppOfArity ``BitVec 1 do return .continue
    let some n ← getNatValue? (← whnfD ty.appArg!) | return .continue
    let nE := mkNatLit n
    if isAdd then
      if let some _ ← bvLit? x then
        if (← bvLit? b).isNone then
          let r ← mkAppM ``HAdd.hAdd #[b, x]
          return .visit { expr := r, proof? := some (← mkAppM ``BitVec.add_comm #[x, b]) }
    let some (_, vb) ← bvLit? b | return .continue
    if let some (isAdd', y, a) := addSub? x then
      if let some (_, va) ← bvLit? a then
        let m := 2 ^ n
        let (lem, c, lhs, resAdd) :=
          match isAdd', isAdd with
          | true, true => (``X86WP.Fold.add_add_fold, (va + vb) % m, (true, a, b), true)
          | true, false => (``X86WP.Fold.add_sub_fold, (va + m - vb) % m, (false, a, b), true)
          | false, true => (``X86WP.Fold.sub_add_fold, (vb + m - va) % m, (false, b, a), true)
          | false, false => (``X86WP.Fold.sub_sub_fold, (va + vb) % m, (true, a, b), false)
        let cE := mkBV nE c
        let l ← if lhs.1 then mkAppM ``HAdd.hAdd #[lhs.2.1, lhs.2.2]
          else mkAppM ``HSub.hSub #[lhs.2.1, lhs.2.2]
        let h ← reflHint l cE
        let p1 ← mkAppM lem #[y, a, b, cE, h]
        let r1 ← if resAdd then mkAppM ``HAdd.hAdd #[y, cE] else mkAppM ``HSub.hSub #[y, cE]
        match ← canon nE n resAdd y cE c with
        | some (r2, p2) => return .visit { expr := r2, proof? := some (← mkEqTrans p1 p2) }
        | none => return .visit { expr := r1, proof? := some p1 }
    match ← canon nE n isAdd x b vb with
    | some (r, p) => return .visit { expr := r, proof? := some p }
    | none => return .continue
  catch _ => return .continue

/-- `Int64.toBitVec` of an `Int64` literal: the `BitVec` literal. -/
def int64Proc : Simp.Simproc := fun e => do
  try
    unless e.isAppOfArity ``Int64.toBitVec 1 do return .continue
    let some i ← int64Lit? e.appArg! | return .continue
    if i < 0 then return .continue
    let r := mkBV (mkNatLit 64) (i % (2 ^ 64 : Int)).toNat
    return .visit { expr := r, proof? := some (← reflHint e r) }
  catch _ => return .continue

def projCtorProc : Simp.Simproc := fun e => do
  try
    let (sx, fld, rest) ← match e with
      | .proj _ i x =>
        let x := x.consumeMData
        let some c := x.getAppFn.constName? | return .continue
        let some (.ctorInfo cv) := (← getEnv).find? c | return .continue
        unless x.getAppNumArgs == cv.numParams + cv.numFields do return .continue
        pure (x, x.getArg! (cv.numParams + i), (#[] : Array Expr))
      | _ =>
        let some f := e.getAppFn.constName? | return .continue
        let some info ← getProjectionFnInfo? f | return .continue
        if info.fromClass then return .continue
        let args := e.getAppArgs
        unless args.size > info.numParams do return .continue
        let x := args[info.numParams]!.consumeMData
        unless x.isAppOf info.ctorName do
          unless info.ctorName == ``MachineData.mk || info.ctorName == ``Reg64s.mk do return .continue
          let some hc := x.getAppFn.constName? | return .continue
          if (← getProjectionFnInfo? hc).isSome then return .continue
          unless (← getConstInfo hc).isDefinition do return .continue
          let x' ← whnfD x
          unless x'.isAppOf info.ctorName && x' != x do return .continue
          let y ← mkFreshUserName `y
          let fn := Lean.mkLambda y .default (← inferType x)
            (mkAppN e.getAppFn ((args.extract 0 info.numParams).push (mkBVar 0) ++
              (args.extract (info.numParams + 1) args.size)))
          let p ← mkCongrArg fn (← reflHint x x')
          let e' := mkAppN e.getAppFn ((args.extract 0 info.numParams).push x' ++
              (args.extract (info.numParams + 1) args.size))
          return .visit { expr := e', proof? := some p }
        let some (.ctorInfo cv) := (← getEnv).find? info.ctorName | return .continue
        unless x.getAppNumArgs == cv.numParams + cv.numFields do return .continue
        pure (x, x.getArg! (cv.numParams + info.i), args.extract (info.numParams + 1) args.size)
    let _ := sx
    let r := (mkAppN fld rest).headBeta
    return .visit { expr := r, proof? := some (← reflHint e r) }
  catch _ => return .continue

/-- The projection simproc, for every term (its own check is a constant-time test of the head). -/
def projProcs : MetaM Simp.Simprocs := do
  let s : Simp.Simprocs := {}
  return s.addCore #[.star] `x86wpProjCtor true (.inl projCtorProc)

def foldProcs : MetaM Simp.Simprocs := do
  let mut s : Simp.Simprocs := {}
  let bv ← mkFreshExprMVar (some (mkConst ``Nat))
  let ty := mkApp (mkConst ``BitVec) bv
  for op in [``HAdd.hAdd, ``HSub.hSub] do
    let x ← mkFreshExprMVar (some ty)
    let y ← mkFreshExprMVar (some ty)
    let e ← mkAppM op #[x, y]
    let keys ← DiscrTree.mkPath e false
    s := s.addCore keys (Name.mkSimple s!"x86wpFold_{op}") true (.inl foldProc)
  let i ← mkFreshExprMVar (some (mkConst ``Int64))
  let keys ← DiscrTree.mkPath (← mkAppM ``Int64.toBitVec #[i]) false
  s := s.addCore keys `x86wpInt64 true (.inl int64Proc)
  return s

/-- The simprocs of the first pass: decided `if`s and arithmetic on `Nat` literals only (the kernel checks
those with its big-number arithmetic): an `if n = 1` of a rule is decided before its branches are
visited (a branch with register reads to unfold behind an undecided `if` sent the first pass into a
`whnf` without end: shifts by an immediate, w-pilot P1/P3/P6). -/
def pass1Procs : MetaM Simp.SimprocsArray := do
  let mut s : Simp.Simprocs := {}
  for (n, post) in [(`reduceIte, false), (`reduceDIte, false), (`Nat.reduceAdd, true),
      (`Nat.reduceSub, true), (`Nat.reduceMul, true), (`Nat.reduceDiv, true), (`Nat.reduceMod, true),
      (`Nat.reducePow, true), (`Nat.reduceAnd, true), (`Nat.reduceOr, true), (`Nat.reduceXor, true),
      (`Nat.reduceShiftLeft, true), (`Nat.reduceShiftRight, true), (`Nat.reduceEqDiff, true),
      (`Nat.reduceLT, true), (`Nat.reduceLeDiff, true), (`Nat.reduceBEq, true), (`Nat.reduceBNe, true)] do
    try s ← s.add n post catch _ => pure ()
  return #[s, ← projProcs]

/-- The simprocs of the second pass: the default ones and the offset folding. -/
def pass2Procs : MetaM Simp.SimprocsArray := return #[← Simp.getSimprocs, ← foldProcs, ← projProcs]

/-- The lemmas of the state normaliser. -/
def wpNormLemmas : List Name :=
  [``X86WP.get64_rax, ``X86WP.get64_rbx, ``X86WP.get64_rcx, ``X86WP.get64_rdx, ``X86WP.get64_rsi, ``X86WP.get64_rdi, ``X86WP.get64_rsp, ``X86WP.get64_rbp, ``X86WP.get64_r8, ``X86WP.get64_r9, ``X86WP.get64_r10, ``X86WP.get64_r11, ``X86WP.get64_r12, ``X86WP.get64_r13, ``X86WP.get64_r14, ``X86WP.get64_r15,
   ``X86WP.set64_rax, ``X86WP.set64_rbx, ``X86WP.set64_rcx, ``X86WP.set64_rdx, ``X86WP.set64_rsi, ``X86WP.set64_rdi, ``X86WP.set64_rsp, ``X86WP.set64_rbp, ``X86WP.set64_r8, ``X86WP.set64_r9, ``X86WP.set64_r10, ``X86WP.set64_r11, ``X86WP.set64_r12, ``X86WP.set64_r13, ``X86WP.set64_r14, ``X86WP.set64_r15,
   ``Reg.base, ``Reg.offset,
   ``X86WP.Flags.res_zf, ``X86WP.Flags.res_sf, ``X86WP.Flags.res_cf, ``X86WP.Flags.res_of,
   ``X86WP.Flags.res_pf, ``X86WP.Flags.add_of, ``X86WP.Cond.o_add, ``X86WP.Cond.no_add, ``X86WP.Flags.dec_of, ``X86WP.Flags.inc_of,
   ``X86WP.Cond.o_dec, ``X86WP.Cond.no_dec, ``X86WP.Cond.o_inc, ``X86WP.Cond.no_inc, ``X86WP.Cond.e_res, ``X86WP.Cond.ne_res, ``X86WP.Cond.s_res, ``X86WP.Cond.ns_res,
   ``UInt64.toBitVec_ofBitVec, ``UInt64.ofBitVec_toBitVec,
   ``Width.bytesv, ``Width.bytes, ``Width.bits, ``BitVec.add_zero, ``BitVec.sub_zero,
   ``BitVec.setWidth_eq, ``BitVec.sub_add_cancel, ``BitVec.add_sub_cancel,
   ``Int64.toBitVec_ofNat, ``Int64.ofBitVec_toBitVec, ``X86WP.afterCall,
   ``X86WP.set_low64, ``X86WP.set_low32, ``X86WP.get_low64, ``X86WP.get_low32, ``X86WP.get_low16, ``X86WP.get_low8,
   ``BitVec.mul_one, ``BitVec.and_self, ``BitVec.or_self, ``BitVec.xor_self,
   ``beq_iff_eq, ``bne_iff_ne, ``Bool.not_eq_true', ``Bool.not_eq_false',
   ``BitVec.take, ``X86WP.shiftMask, ``Int64.toBitVec_neg, ``BitVec.zeroExtend_eq_setWidth,
   ``BitVec.setWidth_zero, ``BitVec.setWidth_setWidth_of_le, ``X86WP.Heap.ptsW, ``X86WP.Heap.ptsWRO,
   ``X86WP.Flags.sub_zf, ``X86WP.Flags.sub_cf, ``X86WP.Flags.logic_zf, ``X86WP.Flags.logic_cf,
   ``X86WP.Flags.logic_of, ``X86WP.Flags.add_zf, ``X86WP.Flags.add_cf,
   ``X86WP.Cond.o_sub, ``X86WP.Cond.no_sub, ``X86WP.Cond.e_sub, ``X86WP.Cond.ne_sub, ``X86WP.Cond.b_sub, ``X86WP.Cond.ae_sub, ``X86WP.Cond.a_sub, ``X86WP.Cond.be_sub, ``X86WP.Cond.s_sub, ``X86WP.Cond.ns_sub, ``X86WP.Cond.p_sub, ``X86WP.Cond.np_sub, ``X86WP.Cond.l_sub, ``X86WP.Cond.ge_sub, ``X86WP.Cond.le_sub, ``X86WP.Cond.g_sub, ``X86WP.Cond.o_logic, ``X86WP.Cond.no_logic, ``X86WP.Cond.b_logic, ``X86WP.Cond.ae_logic, ``X86WP.Cond.e_logic, ``X86WP.Cond.ne_logic, ``X86WP.Cond.be_logic, ``X86WP.Cond.a_logic, ``X86WP.Cond.s_logic, ``X86WP.Cond.ns_logic, ``X86WP.Cond.p_logic, ``X86WP.Cond.np_logic, ``X86WP.Cond.l_logic, ``X86WP.Cond.ge_logic, ``X86WP.Cond.le_logic, ``X86WP.Cond.g_logic, ``X86WP.Cond.e_add, ``X86WP.Cond.ne_add, ``X86WP.Cond.s_add, ``X86WP.Cond.ns_add, ``X86WP.Cond.b_add, ``X86WP.Cond.ae_add,
   ``X86WP.Cond.e_dec, ``X86WP.Cond.ne_dec, ``X86WP.Cond.e_inc, ``X86WP.Cond.ne_inc,
   ``X86WP.Cond.e_neg, ``X86WP.Cond.ne_neg]

def mkNormCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in wpNormLemmas ++ (X86WP.Attr.normNames (← getEnv)).toList do
    let info ← getConstInfo n
    if info.isDefinition then
      thms ← thms.addDeclToUnfold n
    else
      for t in ← mkSimpTheoremFromConst n do
        thms := thms.addSimpTheorem { t with rfl := false, backwardRfl := false }
  Simp.mkContext (config := { proj := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

def normExpr (ctx : Simp.Context) (e : Expr) : MetaM (Expr × Option Expr) := do
  let (r1, _) ← Lean.Meta.simp e ctx (simprocs := ← pass1Procs)
  let (r2, _) ← Lean.Meta.simp r1.expr ctx (simprocs := ← pass2Procs)
  if r1.proof?.isNone && r2.proof?.isNone && r2.expr == e then return (e, none)
  let p1 ← match r1.proof? with
    | some p => pure p
    | none => mkExpectedTypeHint (← mkEqRefl r1.expr) (← mkEq e r1.expr)
  let p2 ← match r2.proof? with
    | some p => pure p
    | none => mkExpectedTypeHint (← mkEqRefl r2.expr) (← mkEq r1.expr r2.expr)
  return (r2.expr, some (← mkEqTrans p1 p2))

/-- Normalise a goal's target in the two passes of `normExpr`; `none` if that closed it. -/
def normTarget (ctx : Simp.Context) (g : MVarId) : MetaM (Option MVarId) := do
  match (← simpTarget g ctx (simprocs := ← pass1Procs) (mayCloseGoal := true)).1 with
  | none => return none
  | some g1 => return (← simpTarget g1 ctx (simprocs := ← pass2Procs) (mayCloseGoal := true)).1

/-- A pure side condition: an equation with an open right side (a shift count: computed), else the
goal normalised, then `rfl`, `decide` on a closed goal, an assumption (up to unfolding), `omega`. -/
def solvePure (ctx : Simp.Context) (g : MVarId) : MetaM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless ← isProp t do return false
  if t.isAppOfArity ``Eq 3 && (t.getArg! 2).getAppFn.isMVar then
    return ← attempt (do
      let (l', p?) ← normExpr ctx (t.getArg! 1)
      unless ← isDefEq (t.getArg! 2) l' do return false
      g.assign (← match p? with | some p => pure p | none => mkEqRefl l')
      return true)
  let some g ← (try normTarget ctx g catch _ => pure (some g)) | return true
  let t := (← instantiateMVars (← g.getType)).consumeMData
  attempt (do withDefault g.refl; return true) <||>
  attempt (do
    if t.hasFVar || t.hasExprMVar then return false
    let d ← mkDecide t
    let r ← withDefault (whnf d)
    unless r.isConstOf ``true do return false
    g.assign (← mkDecideProof t)
    return true) <||>
  attempt (do withDefault g.assumptionCore) <||>
  attempt (do
    match ← applyConst g ``X86WP.Fold.land_lt with
    | [h] =>
      let ht ← instantiateMVars (← h.getType)
      if ht.hasFVar || ht.hasExprMVar then return false
      let r ← withDefault (whnf (← mkDecide ht))
      unless r.isConstOf ``true do return false
      h.assign (← mkDecideProof ht); return true
    | _ => return false) <||>
  attempt (do
    let some g' ← g.falseOrByContra | return true
    g'.withContext do
      let hyps := (← getLocalHyps).toList
      withDefault <| Lean.Elab.Tactic.Omega.omega hyps g'
    return true) <||>
  attempt (do
    let mut thms : SimpTheorems := {}
    for n in [``BitVec.toNat_sub, ``BitVec.toNat_add, ``BitVec.toNat_ofNat, ``BitVec.toNat_mul,
              ``BitVec.toNat_setWidth, ``BitVec.toNat_shiftLeft, ``BitVec.toNat_ushiftRight] do
      thms ← thms.addConst n
    let ctx' ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
    let (r, _) ← simpGoal g ctx' (simprocs := #[← Simp.getSimprocs])
    match r with
    | none => return true
    | some (_, g2) =>
      let some g' ← g2.falseOrByContra | return true
      g'.withContext do
        let hyps := (← getLocalHyps).toList
        withDefault <| Lean.Elab.Tactic.Omega.omega hyps g'
      return true)

/-- `solveOff` with the toNat lemmas of BitVec arithmetic and `extra`. -/
def solveOffWith (extra : List Name) (g : MVarId) : MetaM Bool := g.withContext do
  let mut thms : SimpTheorems := {}
  for n in [``X86WP.bv_add_sub_cancel_left, ``BitVec.sub_self, ``BitVec.toNat_zero, ``BitVec.toNat_mul,
            ``BitVec.toNat_ofNat, ``BitVec.toNat_add, ``BitVec.toNat_sub, ``Nat.zero_add, ``Nat.add_zero] ++ extra do
    thms ← thms.addConst n
  thms ← thms.addDeclToUnfold ``Width.bytes
  thms ← thms.addDeclToUnfold ``AvxWidth.bytes
  let ctx' ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
  let (r, _) ← simpGoal g ctx' (simprocs := #[← Simp.getSimprocs])
  match r with
  | none => return true
  | some (_, g2) =>
    trace[X86WP.xstep] "access offset after simp: {← g2.getType}"
    let some g' ← g2.falseOrByContra | return true
    g'.withContext do
      let hyps := (← getLocalHyps).toList
      try withDefault <| Lean.Elab.Tactic.Omega.omega hyps g'
      catch e => trace[X86WP.xstep] "access omega failed: {e.toMessageData}"; throw e
    return true

def solveOff (g : MVarId) : MetaM Bool := do
  if ← attempt (solveOffWith [] g) then return true
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (·.isConstOf ``BitVec.setWidth)).isSome do return false
  solveOffWith [``BitVec.toNat_setWidth] g

def solveAccess (ctx : Simp.Context) (g : MVarId) : MetaM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let head := t.getAppFn.constName?.getD .anonymous
  if ← attempt (withDefault g.assumptionCore) then return true
  let some g ← (try normTarget ctx g catch _ => pure (some g)) | return true
  if ← attempt (withDefault g.assumptionCore) then return true
  let within := if head == ``X86WP.RdOK then ``X86WP.RdOK.within else ``X86WP.WrOK.within
  g.withContext do
    trace[X86WP.xstep] "access goal: {← g.getType}"
    for h in ← getLocalHyps do
      let ht := (← instantiateMVars (← inferType h)).consumeMData
      let within ← if ht.isAppOf head then pure within
        else if head == ``X86WP.RdOK && ht.isAppOf ``X86WP.WrOK then pure ``X86WP.RdOK.within_wr
        else continue
      if ← attempt (do
          let c ← mkConstWithFreshMVarLevels within
          let (args, _, ty) ← forallMetaTelescope (← inferType c)
          unless args.size == 7 do return false
          unless ← isDefEq ty (← g.getType) do return false
          unless ← isDefEq (← inferType args[5]!) ht do return false
          args[5]!.mvarId!.assign h
          g.assign (mkAppN c args)
          solveOff args[6]!.mvarId!) then return true
    return false

/-- The heap-layer entailment `Q ⊢ P` by cancellation, as `entail`: factors of `P` picked out of `Q`
(cells weakened to `memRegion` where `P` asks for a region), `emp` dropped. -/
partial def hentail (g : MVarId) : MetaM Bool := withReducibleAndInstances do
  let g ← do
    let thms ← ({} : SimpTheorems).addConst ``X86WP.Heap.SepProp.emp_sepConj
    let thms ← thms.addConst ``X86WP.Heap.SepProp.sepConj_emp
    let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
    match (← simpTarget g ctx (mayCloseGoal := false)).1 with
    | some g' => pure g'
    | none => return true
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``X86WP.Heap.SepProp.Entails 2 do return false
  let P := t.getArg! 1
  if P.isMVar then
    let mv := P.mvarId!
    unless ← mv.isAssigned do
      mv.assign (t.getArg! 0)
      let _ ← applyConst g ``X86WP.Heap.hent_refl
      return true
  if ← attempt (do let _ ← applyConst g ``X86WP.Heap.hent_refl; return true) then return true
  if P.isAppOfArity ``X86WP.Heap.SepProp.sepConj 2 then
    let A := P.getArg! 0
    if A.isAppOfArity ``X86WP.Heap.SepProp.sepConj 2 then
      return ← attempt (do
        match ← applyConst g ``X86WP.Heap.hent_assoc with
        | [g'] => hentail g'
        | _ => return false)
    let gs ← applyConst g ``X86WP.Heap.hent_step
    let props ← gs.filterM fun g' => do isProp (← g'.getType)
    let [g1, g2] := props | return false
    unless ← (attempt (hpick g1) <||> attempt (hregion g1)) do return false
    return ← hentail g2
  attempt (do
    let gs ← applyConst g ``X86WP.Heap.hent_leaf
    match ← gs.filterM (fun g' => do isProp (← g'.getType)) with
    | [g'] => attempt (hpick g') <||> attempt (hregion g')
    | _ => return false)
where
  hpick (g : MVarId) : MetaM Bool := do
    for n in hpickLemmas do
      if ← attempt (do
          let gs ← applyConst g n
          gs.allM fun g' => do
            if ← g'.isAssigned then return true
            if !(← isProp (← g'.getType)) then return true
            hpick g') then return true
    return false
  hregion (g : MVarId) : MetaM Bool := do
    if ← attempt (do
        let gs ← applyConst g ``X86WP.hpick_region_top
        let props ← gs.filterM (fun g' => do isProp (← g'.getType))
        match props with
        | h :: rest =>
          unless ← hpick h do return false
          rest.allM fun g' => do solvePure (← mkNormCtx) g'
        | [] => return false) then return true
    if ← attempt (do
        let gs ← applyConst g ``X86WP.hpick_region_of_bytes
        let props ← gs.filterM (fun g' => do isProp (← g'.getType))
        match props with
        | h :: rest =>
          unless ← hpick h do return false
          rest.allM fun g' => do solvePure (← mkNormCtx) g'
        | [] => return false) then return true
    for n in [``X86WP.Heap.hpick_region_of_pts64, ``X86WP.Heap.hpick_region_of_pts32,
              ``X86WP.Heap.hpick_region_of_pts16, ``X86WP.Heap.hpick_region_of_pts8] do
      if ← attempt (do
          let gs ← applyConst g n
          match ← gs.filterM (fun g' => do isProp (← g'.getType)) with
          | [g'] => hpick g'
          | _ => return false) then return true
    return false

mutual
/-- Close a side goal of a rule: an operand fact or a memory pick. A memory pick is first normalised
(`top`), so that the factor is found by reducible matching. -/
partial def solveSide (ctx : Simp.Context) (top : Bool) (g : MVarId) : MetaM Bool := do
  if ← g.isAssigned then return true
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    let isPickShape ← forallTelescope t fun _ b => pure (b.isAppOf ``Std.ExtHashMap.sep)
    let isTgt ← forallTelescope t fun _ b => pure (b.isAppOf ``X86WP.Mech.TargetIs)
    if isTgt then
      for n in [``X86WP.tgt_label, ``X86WP.tgt_reg64, ``X86WP.tgt_mem] do
        if ← attempt (do let gs ← applyConst g n; solveAll ctx true gs) then return true
      return false
    unless isPickShape do
      let (_, g') ← g.intros
      return ← solveSide ctx top g'
  if t.isAppOf ``X86WP.RdOK || t.isAppOf ``X86WP.WrOK then
    return ← solveAccess ctx g
  let lemmas : List Name :=
    match t.getAppFn.constName? with
    | some ``X86WP.RdM => rdLemmas
    | some ``X86WP.OpRdM => opRdLemmas
    | some ``X86WP.WrM => wrLemmas
    | some ``X86WP.AddrEq => addrLemmas
    | some ``X86WP.MemRd => memRdLemmas
    | some ``X86WP.MemWr => memWrLemmas
    | some ``Eq => if (t.getArg! 1).isAppOf ``Reg64s.get then regEqLemmas else []
    | some ``X86WP.Heap.SepProp.Entails => hpickLemmas
    | _ => if t.isForall then pickLemmas else []
  let env ← getEnv
  let lemmas := lemmas ++ (match t.getAppFn.constName? with
    | some h => (X86WP.Attr.sidesFor env h).toList
    | none => [])
  if lemmas.isEmpty then return ← solvePure ctx g
  if [``X86WP.MemRd, ``X86WP.MemWr].contains (t.getAppFn.constName?.getD .anonymous) ||
      !(X86WP.Attr.sidesFor env (t.getAppFn.constName?.getD .anonymous)).isEmpty then
    if ← attempt (do
        let some g' ← normTarget ctx g | return true
        withDefault g'.assumptionCore) then return true
  let isEnt := t.isAppOf ``X86WP.Heap.SepProp.Entails
  let g ← if top && (t.isForall || isEnt) then do
      match ← normTarget ctx g with
      | some g' => pure g'
      | none => return true
    else pure g
  let isPick := (t.isForall && lemmas == pickLemmas) || isEnt
  for n in lemmas do
    if ← attempt (do let gs ← applyConst g n; solveAllK ctx (!isPick) gs (pure true)) then return true
  return false

/-- Close all goals in order; reducible matching only, so a wrong factor is rejected quickly. -/
partial def solveAll (ctx : Simp.Context) (top : Bool) (gs : List MVarId) : MetaM Bool := do
  for g in gs do
    unless ← withReducibleAndInstances (solveSide ctx top g) do
      trace[X86WP.xstep] "side goal not closed: {← g.getType}"
      return false
  return true

/-- `solveSide` with a continuation `k` (the goals after this one): a memory pick (an entailment
`P ⊢ X ∗ F`) enumerates its candidate factors in the order the pick lemmas find them and runs `k` after
each, so a later premise that fails for one factor makes the pick try the next. Any other goal is closed once, then `k`. -/
partial def solveSideK (ctx : Simp.Context) (top : Bool) (g : MVarId) (k : MetaM Bool) : MetaM Bool := do
  if ← g.isAssigned then return ← k
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOf ``X86WP.Heap.SepProp.Entails then
    let g ← if top then do
        match ← normTarget ctx g with
        | some g' => pure g'
        | none => return ← k
      else pure g
    let lemmas := hpickLemmas ++ (X86WP.Attr.sidesFor (← getEnv) ``X86WP.Heap.SepProp.Entails).toList
    for n in lemmas do
      if ← attempt (withReducibleAndInstances do
          let gs ← applyConst g n; solveAllK ctx false gs k) then return true
    trace[X86WP.xstep] "side goal not closed: {← g.getType}"
    return false
  unless ← withReducibleAndInstances (solveSide ctx top g) do
    trace[X86WP.xstep] "side goal not closed: {← g.getType}"
    return false
  k

/-- `solveAll` with a continuation: the goals in order, then `k`, backtracking through memory picks. -/
partial def solveAllK (ctx : Simp.Context) (top : Bool) (gs : List MVarId) (k : MetaM Bool) : MetaM Bool :=
  match gs with
  | [] => k
  | g :: rest => solveSideK ctx top g (solveAllK ctx top rest k)
end

/-- Normalise the state and memory of a goal `wpS p Q E s M`, and the address, state and memory of an
exit `ExitS E a s M`. -/
def normGoal (ctx : Simp.Context) (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let norm (e : Expr) : MetaM (Expr × Expr) := do
    let (e', p) ← normExpr ctx e
    return (e', ← match p with | some p => pure p | none => mkEqRefl e')
  if t.isAppOfArity ``X86WP.wpS 6 then
    let args := t.getAppArgs
    let (s', ps) ← norm args[4]!
    let (M', pM) ← norm args[5]!
    if s' == args[4]! && M' == args[5]! then return g
    let t' := mkAppN t.getAppFn #[args[0]!, args[1]!, args[2]!, args[3]!, s', M']
    let g' ← mkFreshExprSyntheticOpaqueMVar t' (← g.getTag)
    g.assign (← mkAppM ``X86WP.wpS_congr2 #[ps, pM, g'])
    return g'.mvarId!
  if t.isAppOfArity ``X86WP.ExitS 4 then
    let args := t.getAppArgs
    let (a', pa) ← norm args[1]!
    let (s', ps) ← norm args[2]!
    let (M', pM) ← norm args[3]!
    if a' == args[1]! && s' == args[2]! && M' == args[3]! then return g
    let t' := mkAppN t.getAppFn #[args[0]!, a', s', M']
    let g' ← mkFreshExprSyntheticOpaqueMVar t' (← g.getTag)
    g.assign (← mkAppM ``X86WP.ExitS_congr #[pa, ps, pM, g'])
    return g'.mvarId!
  return g

/-- Values deeper than this (`Expr.approxDepth`) are given a name by `nameValues`. -/
def ssaDepth : Nat := 40

def nameValues (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``X86WP.wpS 6 do return g
  let st := t.getAppArgs[4]!
  unless st.isAppOf ``MachineData.mk do return g
  let regs := st.getAppArgs[0]!
  unless regs.isAppOf ``Reg64s.mk do return g
  let mut args : Array GeneralizeArg := #[]
  for f in regs.getAppArgs do
    if f.isAppOfArity ``UInt64.ofBitVec 1 then
      let v := f.appArg!
      if v.approxDepth.toNat > ssaDepth && !v.hasLooseBVars && !(args.any (·.expr == v)) then
        args := args.push { expr := v, xName? := some `v, hName? := some `hv }
  if args.isEmpty then return g
  let (_, g') ← g.generalize args
  return g'

/-- The rules for an operation, by the constructor of `Operation`. -/
def rulesFor (op : Name) : List Name :=
  match op with
  | ``Operation.mov => [``X86WP.wpS_mov]
  | ``Operation.movzx => [``X86WP.wpS_movzx]
  | ``Operation.movsx => [``X86WP.wpS_movsx]
  | ``Operation.lea => [``X86WP.wpS_lea]
  | ``Operation.push => [``X86WP.wpS_push]
  | ``Operation.pop => [``X86WP.wpS_pop]
  | ``Operation.add => [``X86WP.wpS_add]
  | ``Operation.sub => [``X86WP.wpS_sub]
  | ``Operation.cmp => [``X86WP.wpS_cmp]
  | ``Operation.test => [``X86WP.wpS_test]
  | ``Operation.and => [``X86WP.wpS_and]
  | ``Operation.or => [``X86WP.wpS_or]
  | ``Operation.xor => [``X86WP.wpS_xor]
  | ``Operation.jcc => [``X86WP.wpS_jcc]
  | ``Operation.jmp => [``X86WP.wpS_jmp, ``X86WP.wpS_jmp_reg]
  | ``Operation.ret => [``X86WP.wpS_ret]
  | ``Operation.nop => [``X86WP.wpS_nop]
  | ``Operation.nopalign => [``X86WP.wpS_nopalign]
  | ``Operation.inc => [``X86WP.wpS_inc]
  | ``Operation.dec => [``X86WP.wpS_dec]
  | ``Operation.neg => [``X86WP.wpS_neg]
  | ``Operation.not => [``X86WP.wpS_not]
  | ``Operation.adc => [``X86WP.wpS_adc]
  | ``Operation.sbb => [``X86WP.wpS_sbb]
  | ``Operation.shl => [``X86WP.wpS_shl_imm, ``X86WP.wpS_shl_imm0, ``X86WP.wpS_shl_cl]
  | ``Operation.shr => [``X86WP.wpS_shr_imm, ``X86WP.wpS_shr_imm0, ``X86WP.wpS_shr_cl]
  | ``Operation.sar => [``X86WP.wpS_sar_imm, ``X86WP.wpS_sar_imm0, ``X86WP.wpS_sar_cl]
  | ``Operation.rol => [``X86WP.wpS_rol_imm, ``X86WP.wpS_rol_imm0, ``X86WP.wpS_rol_cl]
  | ``Operation.ror => [``X86WP.wpS_ror_imm, ``X86WP.wpS_ror_imm0, ``X86WP.wpS_ror_cl]
  | ``Operation.setcc => [``X86WP.wpS_setcc]
  | ``Operation.cmovcc => [``X86WP.wpS_cmovcc]
  | ``Operation.imul => [``X86WP.wpS_imul2, ``X86WP.wpS_imul3]
  | ``Operation.mul => [``X86WP.wpS_mul]
  | ``Operation.imul1 => [``X86WP.wpS_imul1]
  | ``Operation.xchg => [``X86WP.wpS_xchg]
  | ``Operation.bswap => [``X86WP.wpS_bswap64, ``X86WP.wpS_bswap32]
  | ``Operation.cld => [``X86WP.wpS_cld]
  | ``Operation.std => [``X86WP.wpS_std]
  | _ => []

/-- The fragment of a `wpS` goal, with a block constant unfolded once. -/
def fragHead? (g : MVarId) : MetaM (Option (MVarId × Expr)) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``X86WP.wpS 6 do return none
  let p := t.getAppArgs[1]!
  let p' ← whnfR p
  let p' ← if p'.isAppOfArity ``List.cons 3 then pure p' else do
    match ← unfoldDefinition? p' with
    | some q => whnfR q
    | none => pure p'
  unless p'.isAppOfArity ``List.cons 3 do return none
  let t' := mkAppN t.getAppFn (t.getAppArgs.set! 1 p')
  let g' ← if p' == p then pure g else g.replaceTargetDefEq t'
  return some (g', p'.getAppArgs[1]!)

inductive StepResult where
  | stepped (gs : List MVarId)
  | stuck (g : MVarId)

/-- One step of `xstep` on goal `g`. Every candidate rule is tried; the one that leaves the fewest soft
side conditions wins (a rule whose side condition is false on literals fails outright). -/
def step (ctx : Simp.Context) (g : MVarId) (only : Option (List Name) := none) : MetaM StepResult := do
  let some (g, d) ← fragHead? g | return .stuck g
  let d ← whnfR d
  if d.isAppOfArity ``Kraken.Directive.label 3 then
    let gs ← applyConst g ``X86WP.wpS_label
    return .stepped gs
  unless d.isAppOfArity ``Kraken.Directive.instr 3 do return .stuck g
  let i ← whnfR d.getAppArgs[2]!
  let some iName := i.getAppFn.constName? | return .stuck g
  let key ← if iName == ``Instr.regular || iName == ``Instr.avx then do
      let op ← whnfR i.getAppArgs[2]!
      match op.getAppFn.constName? with
      | some opName => pure opName
      | none => pure iName
    else pure iName
  let start ← saveState
  let mut best : Option (Nat × Meta.SavedState × List MVarId) := none
  let env ← getEnv
  let candidates := match only with
    | some rs => rs
    | none => rulesFor key ++ (X86WP.Attr.rulesFor env key).toList
  for r in candidates do
    start.restore
    let res ← tryCatchRuntimeEx (do
      let gs ← applyConst g r
      let mut side := #[]
      let mut main := #[]
      for g' in gs do
        let ty := (← instantiateMVars (← g'.getType)).consumeMData
        if !(← isProp ty) then continue
        let body ← forallTelescope ty fun _ b => pure b
        if body.isAppOf ``X86WP.wpS || body.isAppOf ``X86WP.ExitS then main := main.push g'
        else side := side.push g'
      let mut soft := #[]
      for g' in side do
        let st ← saveState
        if ← solveAll ctx true [g'] then continue
        st.restore
        let ty := (← instantiateMVars (← g'.getType)).consumeMData
        let isFact := match ty.getAppFn.constName? with
          | some n => [``X86WP.RdM, ``X86WP.OpRdM, ``X86WP.WrM, ``X86WP.AddrEq, ``X86WP.MemRd,
                       ``X86WP.MemWr, ``X86WP.Heap.SepProp.Entails].contains n
          | none => false
        if !isFact && !ty.isForall && ty.hasFVar && !ty.hasExprMVar then
          soft := soft.push g'
        else
          trace[X86WP.xstep] "rule {r}: side goals not closed"
          return none
      let open_ ← main.toList.filterM fun g => return !(← g.isAssigned)
      let normed ← open_.mapM fun g => do nameValues (← normGoal ctx g)
      return some (soft.size, normed ++ soft.toList))
      (fun e => do
        trace[X86WP.xstep] "rule {r} failed: {e.toMessageData}"
        return none)
    if let some (n, goals) := res then
      let better : Bool := match best with
        | some (m, _, _) => n < m
        | none => true
      if better then
        best := some (n, ← saveState, goals)
      if n == 0 then break
  match best with
  | some (_, st, goals) => st.restore; return .stepped goals
  | none => start.restore; return .stuck g

/-- Introduce the binders of a goal (`∀ af,` from an undefined flag, the condition of a branch) and
normalise each hypothesis (a branch condition becomes a `BitVec` comparison). Returns `none` when a
hypothesis normalises to `False` (an infeasible branch: the goal is closed). -/
partial def introAll (ctx : Simp.Context) (g : MVarId) : MetaM (Option MVarId) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isForall do return some g
  let (fv, g) ← g.intro1
  let g ← g.withContext do
    let ty := (← instantiateMVars (← fv.getType)).consumeMData
    if !(← isProp ty) then return some g
    let (ty', p?) ← normExpr ctx ty
    match ← applySimpResultToLocalDecl g fv { expr := ty', proof? := p? } (mayCloseGoal := true) with
    | some (_, g') => return some g'
    | none => return none
  match g with
  | some g => introAll ctx g
  | none => return none

/-- Step goals until none can step; return the goals left. -/
partial def run (ctx : Simp.Context) (fuel : Nat) (gs : List MVarId) : MetaM (List MVarId) := do
  match fuel, gs with
  | 0, _ => return gs
  | _, [] => return []
  | fuel + 1, g :: gs =>
    let some g ← introAll ctx g | run ctx fuel gs
    match ← step ctx g with
    | .stepped new =>
      let new ← new.filterMapM fun g' => do
        let some g' ← introAll ctx g' | return none
        some <$> normGoal ctx g'
      run ctx fuel (new ++ gs)
    | .stuck g' => return g' :: (← run ctx (fuel + 1) gs)

end X86WP.Tac

open X86WP.Tac in
/-- The factors of a `∗`-tree with reducible definitions (`∗`-abbreviations) unfolded, both sides of `xentU`. -/
partial def unfoldFactors (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``X86WP.Heap.SepProp.sepConj 2 then
    return mkAppN e.getAppFn #[← unfoldFactors (e.getArg! 0), ← unfoldFactors (e.getArg! 1)]
  let some c := e.getAppFn.constName? | return e
  if (← getReducibilityStatus c) != .reducible then return e
  if (← getProjectionFnInfo? c).isSome then return e
  match ← unfoldDefinition? e with
  | some e' => unfoldFactors e'.headBeta
  | none => return e

open X86WP.Tac in
/-- `xentU`: `xent` after the normaliser on the target and with `∗`-abbreviations unfolded on both sides; if the
cancellation fails, the two sides as the same factors in another order (`ac_rfl`). (Opt-in: `xent` is unchanged;
w-g53, w-g24, w-g30, w-g40a.) -/
elab "xentU" : tactic => do
  let g ← getMainGoal
  let g ← match ← (try normTarget (← mkNormCtx) g catch _ => pure (some g)) with
    | some g' => pure g'
    | none => replaceMainGoal []; return
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let g ← if t.isAppOfArity ``X86WP.Heap.SepProp.Entails 2 then do
      let l ← unfoldFactors (t.getArg! 0)
      let r ← unfoldFactors (t.getArg! 1)
      g.replaceTargetDefEq (mkAppN t.getAppFn #[l, r])
    else pure g
  let st ← saveState
  if ← hentail g then replaceMainGoal []; return
  st.restore
  replaceMainGoal [g]
  evalTactic (← `(tactic| exact X86WP.Heap.Entails.of_eq (by ac_rfl)))

open X86WP.Tac in
/-- `xent` closes a heap-layer entailment `Q ⊢ P` by cancellation (as `xsep` does for `m ⊨ ·`). -/
elab "xent" : tactic => do
  let g ← getMainGoal
  unless ← hentail g do throwError "xent: could not cancel"
  replaceMainGoal []

open X86WP.Tac in
/-- `xacc` closes an access check `RdOK ea n` / `WrOK ea n` as `xstep` does: a fact of the context, or a span
inside one (`RdOK.within`, `WrOK.within`, a read inside a write fact by `RdOK.within_wr`; the offset by `omega`). -/
elab "xacc" : tactic => do
  let ctx ← mkNormCtx
  let g ← getMainGoal
  unless ← solveAccess ctx g do throwError "xacc: no fact of the context covers the access"
  replaceMainGoal []

/-- `xcall hc` steps a `call` over the contract `hc : c.Meets d target` (`xcall hc with x` names the
contract's ghost value): the target is closed (label or register), the other hypotheses of `wpS_call`
are left as goals in this order: the memory split, the stack alignment, the direction flag, the
arguments, the continuation after the return, the other ends. -/
syntax "xcall " term (" with " term)? : tactic
/-- The target of a call or jump, for every memory and instruction range. -/
macro "xtgt" : tactic => `(tactic| first
  | exact X86WP.tgt_label
  | exact X86WP.tgt_reg64
  | exact X86WP.tgt_mem X86WP.AddrEq.rip_label (X86WP.Heap.MemRd.of_pts64RO (by xent)) (by xacc)
  | exact X86WP.tgt_mem X86WP.AddrEq.rip_label (X86WP.Heap.MemRd.of_pts64 (by xent)) (by xacc)
  | exact X86WP.tgt_mem X86WP.AddrEq.base_disp (X86WP.Heap.MemRd.of_pts64RO (by xent)) (by xacc)
  | exact X86WP.tgt_mem X86WP.AddrEq.base_disp (X86WP.Heap.MemRd.of_pts64 (by xent)) (by xacc))
macro_rules
  | `(tactic| xcall $h) => `(tactic| refine X86WP.wpS_call (F := ?frame) (by xtgt) $h ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)
  | `(tactic| xcall $h with $x) =>
    `(tactic| refine X86WP.wpS_call (x := $x) (F := ?frame) (by xtgt) $h ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)

/-- `xjmpH hc with x`: a tail jump over the contract `hc` (heap layer, `wpS_jmpH`); goals left: the
grant bound, the memory split (`xent`), alignment, direction flag, arguments, the outcomes as exits. -/
syntax "xjmpH " term (" with " term)? : tactic
macro_rules
  | `(tactic| xjmpH $h) => `(tactic| refine X86WP.wpS_jmpH (R := ?frame) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)
  | `(tactic| xjmpH $h with $x) =>
    `(tactic| refine X86WP.wpS_jmpH (x := $x) (R := ?frame) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)

/-- `xcallH hc with x` is `xcall` over the heap layer (`wpS_callH`): goals left: the grant bound
`d ≤ 2^64`, the memory split (an entailment: `xent`), alignment, direction flag, arguments, the
continuation after the return, the other ends. -/
syntax "xcallH " term (" with " term)? : tactic
macro_rules
  | `(tactic| xcallH $h) => `(tactic| refine X86WP.wpS_callH (F := ?frame) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)
  | `(tactic| xcallH $h with $x) =>
    `(tactic| refine X86WP.wpS_callH (x := $x) (F := ?frame) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)

syntax "xcallHe " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
syntax "xcallHe " term:max " with " term:max ppSpace &"frame" ":" ident : tactic
macro_rules
  | `(tactic| xcallHe $h with $x frame : $f) =>
    `(tactic| refine X86WP.wpS_callHe (x := $x) (F := ?$f:ident) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)
macro_rules
  | `(tactic| xcallHe $h with $x (frame := $f)) =>
    `(tactic| refine X86WP.wpS_callHe (x := $x) (F := ?$f:ident) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)

/-- `xjmpHe hc with x (frame := f) (ra := r)`: `xjmpH` with the target read from the contract's entry, the frame hole
named `?f` and the return address `?r` (a goal: give it first) (w-g20). -/
syntax "xjmpHe " term:max " with " term:max " (" &"frame" " := " ident ")" " (" &"ra" " := " ident ")" : tactic
syntax "xjmpHe " term:max " with " term:max ppSpace &"frame" ":" ident ppSpace &"ra" ":" ident : tactic
macro_rules
  | `(tactic| xjmpHe $h with $x frame : $f ra : $r) =>
    `(tactic| refine X86WP.wpS_jmpHe (x := $x) (R := ?$f:ident) (ra := ?$r:ident) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)
macro_rules
  | `(tactic| xjmpHe $h with $x (frame := $f) (ra := $r)) =>
    `(tactic| refine X86WP.wpS_jmpHe (x := $x) (R := ?$f:ident) (ra := ?$r:ident) (by xtgt) $h ?hd ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)

open X86WP.Tac in
/-- `xcallE` steps a `call` as an EXIT of the fragment (a call to an end: a panic function, directly, through
a register or through a GOT cell): the return slot is written below rsp for every return address, and the
goal left is the exit at the target (`∀ ra, ExitS E target s' M'`). -/
elab "xcallE" : tactic => do
  let ctx ← mkNormCtx
  let g ← getMainGoal
  match ← step ctx g (only := some [``X86WP.Mech.wpS_call_endH, ``X86WP.wpS_call_mem_exit,
      ``X86WP.wpS_call_exit, ``X86WP.wpS_call_reg_exit]) with
  | .stepped gs =>
    let gs ← gs.filterMapM fun g' => do
      let some g' ← introAll ctx g' | return none
      some <$> normGoal ctx g'
    replaceMainGoal gs
  | .stuck _ => throwError "xcallE: the head is not a call, or a side goal was not closed"

open X86WP.Tac in
/-- `xsep h` closes `P m` from `h : Q m` by cancelling the factors of the separation-logic assertion
`P` against `Q` (cells may be weakened to `Owned`). -/
elab "xsep" h:term : tactic => withMainContext do
  let g ← getMainGoal
  let hE ← Term.elabTerm h none
  let hT := (← instantiateMVars (← inferType hE)).consumeMData
  if hT.isAppOfArity ``X86WP.Heap.SepProp.Satisfies 2 then
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``X86WP.Heap.SepProp.Satisfies 2 do
      throwError "xsep: the goal is not `m ⊨ P`"
    let entT ← mkAppM ``X86WP.Heap.SepProp.Entails #[hT.getArg! 0, tgt.getArg! 0]
    let eg ← mkFreshExprSyntheticOpaqueMVar entT
    unless ← hentail eg.mvarId! do throwError "xsep: could not cancel{indentExpr entT}"
    g.assign (← mkAppM ``X86WP.Heap.SepProp.Satisfies.mono #[eg, hE])
    replaceMainGoal []
    return
  let .app Q m := hT | throwError "xsep: hypothesis is not `Q m`"
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let .app P _ := tgt | throwError "xsep: goal is not `P m`"
  let entT ← mkForallFVars #[] (← withLocalDeclD `m (← inferType m) fun mv => do
    mkForallFVars #[mv] (← mkArrow (mkApp Q mv) (mkApp P mv)))
  let eg ← mkFreshExprSyntheticOpaqueMVar entT
  unless ← entail eg.mvarId! do throwError "xsep: could not cancel{indentExpr entT}"
  g.assign (mkApp2 eg m hE)
  replaceMainGoal []

open X86WP.Tac in
/-- `xstep` steps every `wpS` goal by the rules of the layer as far as it can (at most `n` steps,
default 10000), stopping at exits, at the end of the fragment and at directives without a rule. -/
elab "xstep" n:(num)? : tactic => do
  let fuel := match n with | some n => n.getNat | none => 10000
  let ctx ← mkNormCtx
  let gs ← getGoals
  let gs' ← run ctx fuel gs
  setGoals gs'

open X86WP.Tac in
/-- `xnorm` normalises the state and memory of a `wpS` or `ExitS` goal (as `xstep` does after a step). -/
elab "xnorm" : tactic => do
  let ctx ← mkNormCtx
  let g ← getMainGoal
  let g' ← normGoal ctx g
  replaceMainGoal [g']
