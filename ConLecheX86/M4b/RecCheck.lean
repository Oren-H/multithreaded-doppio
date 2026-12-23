-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.SumInstall
public import ConLecheX86.M4b.BlockShape
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## The holes: the block's members abstracted to free variables -/

def targetAbsGo (names : List Handle) (lvls : Handle) (holes : List Handle)
    (memo : Std.HashMap Handle Handle) : Nat → Handle → AM σ (Handle × Std.HashMap Handle Handle)
  | 0, _ => fail (.internal "fuel exhausted: targetAbs")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (h, memo)
    | .sort _ => pure (h, memo)
    | .natLit _ | .strLit _ => pure (h, memo)
    | .fvar _ _ => pure (h, memo)
    | .const n us =>
      if us == lvls then
        match names.findIdx? (· == n) with
        | some t =>
          match holes[t]? with
          | some x => pure (x, memo)
          | none => pure (h, memo)
        | none => pure (h, memo)
      else pure (h, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, memo) ← match v with
          | .app a b => do
            let (a', memo) ← targetAbsGo names lvls holes memo fuel a
            let (b', memo) ← targetAbsGo names lvls holes memo fuel b
            let r ← internAppE a' b'
            pure (r, memo)
          | .lam ty body => do
            let (t', memo) ← targetAbsGo names lvls holes memo fuel ty
            let (b', memo) ← targetAbsGo names lvls holes memo fuel body
            let r ← internLamE t' b'
            pure (r, memo)
          | .forallE ty body => do
            let (t', memo) ← targetAbsGo names lvls holes memo fuel ty
            let (b', memo) ← targetAbsGo names lvls holes memo fuel body
            let r ← internForallEE t' b'
            pure (r, memo)
          | .letE ty val body => do
            let (t', memo) ← targetAbsGo names lvls holes memo fuel ty
            let (v', memo) ← targetAbsGo names lvls holes memo fuel val
            let (b', memo) ← targetAbsGo names lvls holes memo fuel body
            let r ← internLetEE t' v' b'
            pure (r, memo)
          | .proj s i sub => do
            let (u, memo) ← targetAbsGo names lvls holes memo fuel sub
            let r ← internProjE s i u
            pure (r, memo)
          | _ => pure (h, memo)
        pure (r, memo.insert h r)

def targetAbs (names : List Handle) (lvls : Handle) (holes : List Handle) (e : Handle) :
    AM σ Handle := do
  let (r, _) ← targetAbsGo names lvls holes {} coreWalkFuel e
  pure r

def targetHoles : List Handle → Nat → AM σ (List Handle)
  | [], _ => pure []
  | ty :: tys, base => do
    let v ← internFVarE base ty
    let vs ← targetHoles tys (base + 1)
    pure (v :: vs)

/-! ## The major -/

structure TargetMajor where
  ind : Handle
  lvls : Handle
  ds : List Handle
  nPc : Nat
  nIdx : Nat
  ctors : List (CValH × Nat)
  member : Option Nat
  /-- the positivity walk's recorded normal forms of this class's constructors
  (`targetMajorNfs`, K.53′) -/
  nfs : List NestCtorNf := []
  /-- the recursor's prefix openers, the context the class is compared in -/
  pfvs : List Handle := []
  deriving Inhabited

def targetMajorDefault : AM σ TargetMajor := do
  let anon ← internNNode .anonymous
  let ls ← pinEmptyLevels
  pure { ind := anon, lvls := ls, ds := [], nPc := 0, nIdx := 0, ctors := [],
         member := none, nfs := [], pfvs := [] }

def targetMajorAt (ms : List TargetMajor) (c : Nat) : AM σ TargetMajor :=
  match ms[c]? with
  | some m => pure m
  | none => targetMajorDefault

def eraseFVarTys (e : Handle) : AM σ Handle :=
  replaceFVars .erase e

def targetCanonParams (pfvs : List Handle) (e : Handle) : AM σ Handle :=
  replaceFVars (.canon pfvs) e

def targetParamsDefEq (mode : CheckMode) (fe : EnvV) (d : Nat) (names : List Handle)
    (lvls : Handle) (holes pfvs : List Handle) : List Handle → List Handle → AM σ Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    let closed ← do
      if (← bvarB coreWalkFuel a) != 0 then pure false
      else if (← bvarB coreWalkFuel b) != 0 then pure false
      else if (← fvarB coreWalkFuel a) > pfvs.length then pure false
      else pure (decide ((← fvarB coreWalkFuel b) ≤ pfvs.length))
    if !closed then pure false
    else
      let ac ← targetCanonParams pfvs a
      let a' ← targetAbs names lvls holes ac
      let bc ← targetCanonParams pfvs b
      let b' ← targetAbs names lvls holes bc
      if a' == b' then targetParamsDefEq mode fe d names lvls holes pfvs as bs
      else
        let _ ← inferTypeCore mode fe checkFuel d a'
        let _ ← inferTypeCore mode fe checkFuel d b'
        if ← isDefEqCore mode fe checkFuel d a' b' then
          targetParamsDefEq mode fe d names lvls holes pfvs as bs
        else pure false
  | _, _ => pure false

def targetClassMatch (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys pfvs : List Handle) (us : Handle) (ds : List Handle) (lvls : Handle)
    (eds : List Handle) : AM σ Bool := do
  match ← lvlsEq? us lvls with
  | some true => do
    let names := p.memberNames
    let blvls ← paramLevels p.lps
    let holes ← targetHoles formerTys pfvs.length
    targetParamsDefEq mode fe (pfvs.length + formerTys.length) names blvls holes pfvs ds eds
  | _ => pure false

def targetMajorNfs (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys pfvs : List Handle) (us : Handle) (ds : List Handle)
    (ctors : List (CValH × Nat)) : List NestCtorNf → AM σ (List NestCtorNf)
  | [] => pure []
  | e :: es => do
    let rest ← targetMajorNfs mode fe p formerTys pfvs us ds ctors es
    if ctors.any (·.1.name == e.ctor) then
      if ← targetClassMatch mode fe p formerTys pfvs us ds e.lvls e.ds then
        pure (e :: rest)
      else pure rest
    else pure rest

def targetCtorsOf (fe : EnvV) (I : Handle) : AM σ (Option (Nat × List (CValH × Nat))) :=
  nestContainer fe I

def targetOutsideInst (mode : CheckMode) (fe : EnvV) (I : Handle) (us : Handle)
    (ds : List Handle) : AM σ (Nat × Handle) := do
  match ← fe.find? I with
  | some (.indInfo cvI capsI) => do
    let tyI ← familyTelescope mode fe cvI capsI
    let tl ← instLPFast coreWalkFuel cvI.levelParams us tyI
    match ← instPisWith ds tl with
    | none => fail (.invalid "target rec: the major's type former does not bind its \
        parameters (official: ill-formed inductive type)")
    | some ty => do
      let (ibs, s) ← piBinders coreWalkFuel ty
      match ← view s with
      | .sort l => pure (ibs.length, l)
      | _ => fail (.invalid "target rec: the major's type former is not a telescope ending \
          in a sort (official: type expected)")
  | _ => fail (.invalid "target rec: the recursor's major is not a stored inductive")

/-! ## A recursor's class, resolved -/

def targetMajorOf (mode : CheckMode) (fe : EnvV) (p : BlockShape) (pfvs fvs : List Handle)
    (mty : Handle) :
    AM σ TargetMajor := do
  let args ← getAppArgs coreWalkFuel mty
  let hd ← getAppFn coreWalkFuel mty
  if (← tagOf hd) == ETag.const then
    match ← viewConst hd with
    | none => failDanglingE
    | some (I, us) =>
      match p.memberNames.findIdx? (· == I) with
      | some t => do
        let ms ← unwrapOr p.members[t]? (.internal "target rec: member")
        let blvls ← paramLevels p.lps
        let pf := fvs.take p.nP
        if us == blvls && args.take p.nP == pf then
          pure { ind := I, lvls := us, ds := pf, nPc := p.nP, nIdx := ms.nIdx,
                 ctors := ms.ctors, member := some t, nfs := [], pfvs := pfvs }
        else
          fail (.invalid "target rec: the recursor's major premise is not the member at its \
            parameters and its index binders")
      | none => do
        let q ← pinQuot
        if I == q then
          fail (.invalid "target rec: the recursor's major is Quot, which is no inductive")
        else
          match ← targetCtorsOf fe I with
          | none => fail (.invalid "target rec: the recursor's major is not a stored inductive")
          | some (nPc, ctors) => do
            let ds := args.take nPc
            if ds.length != nPc then
              fail (.invalid "target rec: the major's parameters mention more than the \
                recursor's parameters")
            else
              let closed ← ds.allM fun x => do
                if (← bvarB coreWalkFuel x) != 0 then pure false
                else pure (decide ((← fvarB coreWalkFuel x) ≤ p.nP))
              if !closed then
                fail (.invalid "target rec: the major's parameters mention more than the \
                  recursor's parameters")
              else
                let names := p.memberNames
                unless ← ds.anyM (fun x => nestOcc names 0 0 x) do
                  fail (.invalid "target rec: the recursor's major is an outside inductive \
                    at an instantiation that is no auxiliary type of the block (official \
                    generates no such auxiliary recursor: `elim_nested_inductive`, \
                    `is_nested`)")
                let (nIdx, sI) ← targetOutsideInst mode fe I us ds
                unless ← liftFueled "level comparison" (← lvlEq? sI p.resSort) do
                  fail (.invalid "target rec: the recursor's major lives in another \
                    universe than the block (Q1)")
                pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx,
                       ctors := ctors, member := none, nfs := [], pfvs := pfvs }
  else
    fail (.invalid "target rec: the recursor's major premise is not an inductive's \
      application")

def targetPinTys (mode : CheckMode) (fe : EnvV) (d : Nat) : List Handle → AM σ Unit
  | [] => pure ()
  | x :: xs => do
    let _ ← inferTypeCore mode fe checkFuel d x
    targetPinTys mode fe d xs

def targetMajorPins (mode : CheckMode) (fe : EnvV) (rP : Nat) (M : TargetMajor) :
    AM σ Unit := do
  match M.member with
  | some _ => pure ()
  | none => do
    targetPinTys mode fe rP M.ds
    familyKeyCheck mode fe rP M.ind M.lvls M.ds

/-! ## The recursor records' pins -/

def targetRecPins (p : BlockShape) (block : List CInfoH) : AM σ Unit := do
  unless blockRecLpsOk p do
    fail (.invalid "target rec: the recursor's level parameters are not the generated ones")
  unless ← blockRecNamesUnreserved p.recs do
    fail (.invalid "target rec: a recursor is named for a literal guard's slot or a certified \
      Nat operation")
  let own := p.recs.filter fun rc => rc.tgt < p.k
  unless ← blockRecNameSetOk p.members own do
    fail (.invalid "target rec: the block's recursor names are not the generated ones \
      (one T.rec per member)")
  let n₀ ← match p.members with
    | [] => internNNode .anonymous
    | ms :: _ => pure ms.cvT.name
  let aux := p.recs.filter fun rc => !(rc.tgt < p.k)
  let wantAux ← (List.range aux.length).mapM fun i => do
    internNNode (.str n₀ (← internS s!"rec_{i + 1}"))
  let gotAux := aux.map (·.cvR.name)
  unless gotAux.length == wantAux.length && wantAux.all (gotAux.contains ·) &&
      gotAux.all (wantAux.contains ·) do
    fail (.invalid "target rec: the block's auxiliary recursor names are not the generated \
      ones (T.rec_1 … T.rec_n)")
  unless nameNodup (p.recs.map (·.cvR.name)) do
    fail (.invalid "target rec: two recursors of the block share a name")
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    unless cvTs.length == p.k && rs.length == p.recs.length &&
        p.allCtors.map (·.1.name) == cs.map (·.1.name) do
      fail (.invalid "target rec: the recursor record is not the generated recursor \
        (constructor grouping)")
  | none => fail (.invalid "target rec: the block does not split")

/-! ## A class's constructors, and node agreement (K.53′) -/

def targetCtorAt (M : TargetMajor) (c : CValH) : AM σ Handle :=
  match M.member with
  | some _ => pure c.type
  | none => instLPFast coreWalkFuel c.levelParams M.lvls c.type

def targetK53 (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (Mc : TargetMajor) (tele : List Handle) (majDom f : Handle) : AM σ Bool := do
  match ← stripPis tele.length f with
  | none => pure false
  | some (teleW, leafW) => do
    let ew ← teleW.mapM fun b => eraseFVarTys b
    let et ← tele.mapM fun b => eraseFVarTys b
    if ew != et then pure false
    else
      let lh ← getAppFn coreWalkFuel leafW
      let mh ← getAppFn coreWalkFuel majDom
      if (← tagOf lh) == ETag.const && (← tagOf mh) == ETag.const then
        match ← viewConst lh with
        | none => failDanglingE
        | some (I', us') =>
          match ← viewConst mh with
          | none => failDanglingE
          | some (I, _) => do
            let la ← getAppArgs coreWalkFuel leafW
            let ma ← getAppArgs coreWalkFuel majDom
            if !(I' == I && la.length == ma.length) then pure false
            else
              let le ← (la.drop Mc.nPc).mapM eraseFVarTys
              let me ← (ma.drop Mc.nPc).mapM eraseFVarTys
              if le != me then pure false
              else
                let lp := la.take Mc.nPc
                let hd ← internConstE I' us'
                let app ← mkAppN hd lp
                if ← nestOcc p.memberNames 0 0 app then
                  targetClassMatch mode fe p formerTys Mc.pfvs Mc.lvls Mc.ds us' lp
                else pure false
      else pure false

def targetPiDomsWith : List Handle → Handle → AM σ (Option (List Handle))
  | [], _ => pure (some [])
  | x :: xs, e => do
    if (← tagOf e) == ETag.forallE then
      match ← viewBind e with
      | none => failDanglingE
      | some (d, b) => do
        let b' ← instantiate1Fast coreWalkFuel b x 0
        match ← targetPiDomsWith xs b' with
        | some ds => pure (some (d :: ds))
        | none => pure none
    else pure none

/-! ## The stored family -/

def abstractPrefix (k c : Nat) (e : Handle) : AM σ Handle :=
  abstractRangeFast coreWalkFuel e 0 k c

def abstractPrefixList (rP : Nat) : List Handle → AM σ (List Handle)
  | [] => pure []
  | d :: ds => do
    let x ← abstractPrefix rP 0 d
    let xs ← abstractPrefixList rP ds
    pure (x :: xs)

def auxRuleFire (M : TargetMajor) (rP : Nat) : AM σ RecRuleFireH := do
  let lvls ← viewLs M.lvls
  let pins ← abstractPrefixList rP M.ds
  pure (.nested lvls pins)

def ruleOutAll (out : List (CValH × TargetMajor × List Handle)) :
    List (CValH × TargetMajor × List Handle) :=
  out.map fun g => (g.1, { g.2.1 with ctors := [] }, [])

def recKExpected (p : BlockShape) (M : TargetMajor) : Bool :=
  match M.member, M.ctors with
  | some _, [c] => (p.flagsAt 0).isK && c.2 == 0
  | _, _ => false

def blockNestedBit (p : BlockShape) (kinds : List (List (List NestFieldKind))) : Bool :=
  if nestKindsFlat kinds then p.recs.any (fun rc => !(rc.tgt < p.k)) else true

def ruleBinds (rP : Nat) (r : RecRuleH) : AM σ Unit := do
  match ← stripLams (rP + r.nfields) r.rhs with
  | some _ => pure ()
  | none => fail (.invalid "the recursor 's rule for  is not written as a function of the recursor's  leading arguments and the constructor's  fields")

end ConLecheX86.Model.Ind
