-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.RecCheck
public import ConLecheX86.M4b.ClassRead
public import ConLecheX86.M4b.BlockRec
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## The generator -/

inductive ClassField where
  | ordinary
  | recursive (cls : Nat) (tele : Nat)
  deriving DecidableEq, Repr, Inhabited

structure ClassCtor where
  cv : CValH
  nF : Nat
  kinds : List ClassField
  tyD : Handle
  tyN : Handle
  deriving Inhabited

def closeLamsGo (i : Nat) : Nat → List Handle → Handle → AM σ Handle
  | k, [], body => abstractRangeFast coreWalkFuel body i k 0
  | k, dom :: bs, body => do
    let d' ← abstractRangeFast coreWalkFuel dom i k 0
    let inner ← closeLamsGo i (k + 1) bs body
    internE (.lam d' inner)

def closeLams (bs : List Handle) (i : Nat) (body : Handle) : AM σ Handle :=
  closeLamsGo i 0 bs body

structure ClassGen where
  nP : Nat
  params : List Handle
  cls : List TargetMajor
  /-- per class, the former's type (its own levels instantiated) -/
  formerTys : List Handle
  slots : List ClassSlot
  ctors : List (List ClassCtor)
  elim : Handle
  /-- the generated prefix binders (`ClassGen.prefixBinders`), computed once -/
  pre : List Handle

def exprGetD (xs : List Handle) (i : Nat) : AM σ Handle :=
  match xs[i]? with
  | some x => pure x
  | none => internE (.bvar 0)

def classBinder (x : Handle) : AM σ Handle := fvarTypeD x

def ClassGen.binder (_g : ClassGen) (x : Handle) : AM σ Handle := fvarTypeD x

def ClassGen.slotVar (g : ClassGen) (s : Nat) : AM σ Handle := do
  let z ← internE (.sort (← zeroLevel))
  internE (.fvar (g.nP + s) z)

def ClassGen.motVar (g : ClassGen) (c : Nat) : AM σ Handle :=
  g.slotVar ((ClassRead.motiveSlot g.slots c).getD 0)

def ClassGen.major (g : ClassGen) (c d : Nat) : AM σ (Option (List Handle × Handle)) := do
  let ci ← targetMajorAt g.cls c
  let fty ← exprGetD g.formerTys c
  match ← instPisWith ci.ds fty with
  | none => pure none
  | some ty =>
    match ← openPisAtFvarsF ci.nIdx ty d with
    | none => pure none
    | some (ifs, _) => do
      let hd ← internE (.const ci.ind ci.lvls)
      let maj ← mkAppN hd (ci.ds ++ ifs)
      pure (some (ifs, maj))

def ClassGen.motiveTy (g : ClassGen) (c d : Nat) : AM σ (Option Handle) := do
  match ← g.major c d with
  | none => pure none
  | some (ifs, maj) => do
    let srt ← internE (.sort g.elim)
    let body ← internE (.forallE maj srt)
    let bs ← ifs.mapM classBinder
    let r ← closeTelescope bs d body
    pure (some r)

def ClassGen.ihParts (g : ClassGen) (t tele : Nat) (w : Handle) (d : Nat) :
    AM σ (Option (List Handle × List Handle)) := do
  match ← openPisAtFvarsF tele w d with
  | none => pure none
  | some (xs, leaf) => do
    let nPc := match g.cls[t]? with | some m => m.nPc | none => 0
    let args ← getAppArgs coreWalkFuel leaf
    pure (some (xs, args.drop nPc))

def ClassGen.minorTy (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    AM σ (Option Handle) := do
  let ci ← targetMajorAt g.cls c
  match ← openPisAtFvarsF x.nF x.tyD d with
  | none => pure none
  | some (fvs, res) =>
    match ← targetPiDomsWith fvs x.tyN with
    | none => pure none
    | some ws => do
      let recs := (List.range x.nF).filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      let rec ihsGo : Nat → List (Nat × Nat × Nat) → AM σ (Option (List Handle))
        | _, [] => pure (some [])
        | l, (i, t, tele) :: rest => do
          let e := d + x.nF + l
          let w ← exprGetD ws i
          match ← g.ihParts t tele w e with
          | none => pure none
          | some (xs, idx) => do
            let f ← exprGetD fvs i
            let fx ← mkAppN f xs
            let mt ← g.motVar t
            let body ← mkAppN mt (idx ++ [fx])
            let bs ← xs.mapM g.binder
            let ih ← closeTelescope bs e body
            match ← ihsGo (l + 1) rest with
            | none => pure none
            | some ihs => pure (some (ih :: ihs))
      match ← ihsGo 0 recs with
      | none => pure none
      | some ihs => do
        let ra ← getAppArgs coreWalkFuel res
        let cc ← internE (.const x.cv.name ci.lvls)
        let capp ← mkAppN cc (ci.ds ++ fvs)
        let mc ← g.motVar c
        let concl ← mkAppN mc (ra.drop ci.nPc ++ [capp])
        let fbs ← fvs.mapM g.binder
        let r ← closeTelescope (fbs ++ ihs) d concl
        pure (some r)

def ClassGen.prefixBinders (g : ClassGen) : AM σ (Option (List Handle)) := do
  let pbs ← g.params.mapM g.binder
  let rec slotsGo : Nat → List ClassSlot → AM σ (Option (List Handle))
    | _, [] => pure (some [])
    | s, sl :: sls => do
      let d := g.nP + s
      let ty? ← match sl with
        | .motive _ =>
          let c := ((g.slots.take s).filter fun s' =>
            match s' with | .motive _ => true | _ => false).length
          g.motiveTy c d
        | .minor c C _ =>
          match (g.ctors.getD c []).find? (·.cv.name == C) with
          | none => pure none
          | some x => g.minorTy c x d
      match ty? with
      | none => pure none
      | some ty =>
        match ← slotsGo (s + 1) sls with
        | none => pure none
        | some rest => pure (some (ty :: rest))
  match ← slotsGo 0 g.slots with
  | none => pure none
  | some sbs => pure (some (pbs ++ sbs))

def classGenRecTy (g : ClassGen) (c : Nat) : AM σ (Option Handle) := do
  let rP := g.pre.length
  match ← g.major c rP with
  | none => pure none
  | some (ifs, maj) => do
    let t ← internE (.fvar (rP + ifs.length) maj)
    let ibs ← ifs.mapM g.binder
    let bs := g.pre ++ ibs ++ [maj]
    let mv ← g.motVar c
    let body ← mkAppN mv (ifs ++ [t])
    let r ← closeTelescope bs 0 body
    pure (some r)

def classRecOf (recCls : List Nat) (cvGs : List CValH) (t : Nat) : Option Handle :=
  ((List.range cvGs.length).find? fun r => recCls.getD r 0 == t).map fun r =>
    (cvGs.getD r default).name

def classGenRule (g : ClassGen) (recCls : List Nat) (cvGs : List CValH)
    (rlvls : Handle) (c : Nat) (x : ClassCtor) : AM σ (Option Handle) := do
  let rP := g.pre.length
  let hit := ((List.range g.slots.length).zip g.slots).find? fun (_, sl) =>
    match sl with
    | .minor c' C _ => c' == c && C == x.cv.name
    | .motive _ => false
  match hit with
  | none => pure none
  | some (s, _) =>
    match ← openPisAtFvarsF x.nF x.tyD rP with
    | none => pure none
    | some (fvs, _) =>
      match ← targetPiDomsWith fvs x.tyN with
      | none => pure none
      | some ws => do
        let pvars ← (List.range rP).mapM fun i =>
          if i < g.nP then exprGetD g.params i else g.slotVar (i - g.nP)
        let rec callsGo : Nat → Nat → AM σ (Option (List Handle))
          | 0, _ => pure (some [])
          | n + 1, i => do
            match x.kinds.getD i .ordinary with
            | .ordinary => callsGo n (i + 1)
            | .recursive t tele => do
              let w ← exprGetD ws i
              match ← g.ihParts t tele w (rP + x.nF) with
              | none => pure none
              | some (xs, idx) =>
                match classRecOf recCls cvGs t with
                | none => pure none
                | some r => do
                  let f ← exprGetD fvs i
                  let fx ← mkAppN f xs
                  let rc ← internE (.const r rlvls)
                  let app ← mkAppN rc (pvars ++ idx ++ [fx])
                  let bs ← xs.mapM g.binder
                  let call ← closeLams bs (rP + x.nF) app
                  match ← callsGo n (i + 1) with
                  | none => pure none
                  | some rest => pure (some (call :: rest))
        match ← callsGo x.nF 0 with
        | none => pure none
        | some ihs => do
          let sv ← g.slotVar s
          let body ← mkAppN sv (fvs ++ ihs)
          let fbs ← fvs.mapM g.binder
          let r ← closeLams (g.pre ++ fbs) 0 body
          pure (some r)

/-! ## The stage -/

def ClassSlot.isMinor : ClassSlot → Bool
  | .minor .. => true
  | .motive _ => false

def classMinorSlot (rd : ClassRead) (c : Nat) (C : Handle) : AM σ (Nat × List (Nat × Nat)) := do
  let hits := (List.range rd.slots.length).filterMap fun s =>
    match (rd.slots[s]? : Option ClassSlot) with
    | some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs) else none
    | _ => none
  match hits with
  | [h] => pure h
  | _ => fail (.invalid "generated recursor: the recursors' prefix does not have exactly one \
      minor premise for  (official: invalid recursor)")

def classFieldsOf (p : BlockShape) (ihs : List (Nat × Nat)) :
    Nat → List Handle → AM σ (List ClassField)
  | _, [] => pure []
  | i, f :: fs => do
    let w ← fvarTypeD f
    let occ ← nestOcc p.memberNames 0 0 w
    let hits := ihs.filter (·.1 == i)
    if !occ && hits.length == 0 then do
      let rest ← classFieldsOf p ihs (i + 1) fs
      pure (.ordinary :: rest)
    else if occ && hits.length == 1 then do
      let (bs, _) ← piBinders coreWalkFuel w
      let rest ← classFieldsOf p ihs (i + 1) fs
      pure (.recursive (hits.getD 0 default).2 bs.length :: rest)
    else
      fail (.invalid "generated recursor: the inductive hypotheses of 's minor premise are \
        not its recursive fields (official: invalid recursor)")

def classNodesAgree (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (mc : TargetMajor) (tele : List Handle) (leaf : Handle) (fvs : List Handle)
    (i : Nat) : List NestCtorNf → AM σ Unit
  | [] => pure ()
  | e :: es => do
    let o ← targetPiDomsWith fvs e.ty
    let doms := o.getD []
    match doms[i]? with
    | none => fail (.invalid "generated recursor: a recorded normal form of  is too short")
    | some f =>
      if ← targetK53 mode fe p formerTys mc tele leaf f then
        classNodesAgree mode fe p formerTys mc tele leaf fvs i es
      else
        fail (.invalid "generated recursor: field  of  does not land at its inductive \
          hypothesis's class at every node of the positivity check (official: invalid recursor)")

def classLeafAt (m : TargetMajor) (leaf : Handle) : AM σ Bool := do
  let hd ← getAppFn coreWalkFuel leaf
  if (← tagOf hd) == ETag.const then
    match ← viewConst hd with
    | none => failDanglingE
    | some (I, _) => pure (I == m.ind)
  else pure false

def classFieldsAgree (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (ms : List TargetMajor) (fvs : List Handle) (es : List NestCtorNf) :
    Nat → List ClassField → AM σ Unit
  | _, [] => pure ()
  | i, .ordinary :: ks => classFieldsAgree mode fe p formerTys ms fvs es (i + 1) ks
  | i, .recursive t tele :: ks => do
    let fv ← exprGetD fvs i
    let fty ← fvarTypeD fv
    match ← stripPis tele fty with
    | none => fail (.internal "generated recursor: field telescope")
    | some (teleB, leaf) => do
      let mt ← targetMajorAt ms t
      if ← classLeafAt mt leaf then do
        classNodesAgree mode fe p formerTys mt teleB leaf fvs i es
        classFieldsAgree mode fe p formerTys ms fvs es (i + 1) ks
      else
        fail (.invalid "generated recursor: field  of  does not end in its inductive \
          hypothesis's class (official: invalid recursor)")

def classCtorOf (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (ctor : CValH × Nat) :
    AM σ ClassCtor := do
  let m ← targetMajorAt ms c
  let es := m.nfs.filter (·.ctor == ctor.1.name)
  match es with
  | [] => fail (.internal "generated recursor: the constructor  of a class has no entry in \
      the positivity check's table")
  | e0 :: _ => do
    let (_, ihs) ← classMinorSlot rd c ctor.1.name
    match ← openPisAtFvarsF ctor.2 e0.ty (p.nP + p.k) with
    | none => fail (.internal "generated recursor: datum telescope")
    | some (fvs, _) => do
      let kinds ← classFieldsOf p ihs 0 fvs
      classFieldsAgree mode fe p formerTys ms fvs es 0 kinds
      let t0 ← targetCtorAt m ctor.1
      match ← instPisWith m.ds t0 with
      | none => fail (.internal "generated recursor: constructor parameter telescope")
      | some tyD => pure ⟨ctor.1, ctor.2, kinds, tyD, e0.ty⟩

def classCtorsOf (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) (c : Nat) :
    List (CValH × Nat) → AM σ (List ClassCtor)
  | [] => pure []
  | ctor :: cs => do
    let x ← classCtorOf mode fe p formerTys rd ms c ctor
    let xs ← classCtorsOf mode fe p formerTys rd ms c cs
    pure (x :: xs)

def classesCtors (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) : Nat → List TargetMajor → AM σ (List (List ClassCtor))
  | _, [] => pure []
  | c, m :: rest => do
    let xs ← classCtorsOf mode fe p formerTys rd ms c m.ctors
    let xss ← classesCtors mode fe p formerTys rd ms (c + 1) rest
    pure (xs :: xss)

def classMajors (mode : CheckMode) (fe : EnvV) (p : BlockShape) (pfvs : List Handle) :
    List ClassKey → AM σ (List TargetMajor)
  | [] => pure []
  | key :: keys => do
    let hd ← internE (.const key.ind key.lvls)
    let mty ← mkAppN hd key.ds
    let m ← targetMajorOf mode fe p pfvs pfvs mty
    targetMajorPins mode fe p.nP m
    let ms ← classMajors mode fe p pfvs keys
    pure (m :: ms)

def classesNfs (mode : CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (tbl : List NestCtorNf) : List TargetMajor → AM σ (List TargetMajor)
  | [] => pure []
  | m :: ms => do
    let es ← targetMajorNfs mode fe p formerTys m.pfvs m.lvls m.ds m.ctors tbl
    let rest ← classesNfs mode fe p formerTys tbl ms
    pure ({ m with nfs := es } :: rest)

def classFormerTy (mode : CheckMode) (fe : EnvV) (formers : List CValH)
    (m : TargetMajor) : AM σ Handle :=
  match m.member with
  | some t =>
    match formers[t]? with
    | some cv => pure cv.type
    | none => internE (.bvar 0)
  | none => do
    match ← fe.find? m.ind with
    | some (.indInfo cv caps) => do
      let ty ← familyTelescope mode fe cv caps
      instLPFast coreWalkFuel cv.levelParams m.lvls ty
    | _ => fail (.internal "generated recursor: a class's former vanished")

def classConstOk (mode : CheckMode) (fe : EnvV) (cv : CValH) : AM σ Unit := do
  if (← fe.find? cv.name).isSome then
    fail (.invalid "duplicate declaration")
  unless ← litShapeOk (.axiomInfo cv) do
    fail (.notImplemented "a declaration at a literal's name with another shape ()")
  unless nameNodup cv.levelParams do
    fail (.invalid "duplicate universe parameters in")
  unless ← looseBVarsBoundedFast coreWalkFuel 0 cv.type do
    fail (.internal "generated recursor: loose bound variable in type of")
  if ← hasFvarFast coreWalkFuel cv.type then
    fail (.internal "generated recursor: free variable in type of")
  unless ← allLevelParamsDefined cv.levelParams cv.type do
    fail (.invalid "undeclared universe parameter in type of")
  unless ← constsResolveFFast fe cv.type do
    fail (← unresolvedConstsError "type of" cv.type)
  let stype ← inferTypeCore mode fe checkFuel 0 cv.type
  let _u ← ensureSortCore mode fe checkFuel 0 stype

def classRecTyCheck (mode : CheckMode) (fe : EnvV) (cvRi cvG : CValH) : AM σ Unit := do
  classConstOk mode fe cvG
  unless ← isDefEqCore mode fe checkFuel 0 cvRi.type cvG.type do
    fail (.invalid "generated recursor: the type of  is not the generated one \
      (official: invalid recursor)")

def classRecTyOk (mode : CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) (rc : RecShape)
    (cvRi : CValH) (c : Nat) : AM σ CValH := do
  let ci ← targetMajorAt g.cls c
  unless rc.tgt == ci.member.getD k do
    fail (.invalid "generated recursor: the recursor record's member is not its class's")
  unless rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx do
    fail (.invalid "generated recursor: the recursor record's rule prefix or major index is \
      not the generated one")
  match ← classGenRecTy g c with
  | none => fail (.internal "generated recursor: recursor type")
  | some gty => do
    let cvG : CValH := ⟨rc.cvR.name, rc.cvR.levelParams, gty⟩
    classRecTyCheck mode fe cvRi cvG
    pure cvG

def classRecTysOk (mode : CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    List RecShape → List CValH → List Nat → AM σ (List CValH)
  | rc :: rcs, cvRi :: cvs, c :: cs => do
    let x ← classRecTyOk mode fe g k rc cvRi c
    let xs ← classRecTysOk mode fe g k rcs cvs cs
    pure (x :: xs)
  | [], _, _ => pure []
  | _, _, _ => fail (.internal "generated recursor: recursor list")

def classRuleCheck (mode : CheckMode) (feR : EnvV) (pushed : List Handle) (cvR : CValH)
    (n : Nat) (gen : Handle) : AM σ Unit := do
  unless ← looseBVarsBoundedFast coreWalkFuel 0 gen do
    fail (.internal "generated recursor: a rule of  is not closed")
  if ← hasFvarFast coreWalkFuel gen then
    fail (.internal "generated recursor: a rule of  is not closed")
  unless ← allLevelParamsDefined cvR.levelParams gen do
    fail (.internal "generated recursor: a rule of  names an undeclared universe parameter")
  unless ← constsResolveFFast feR gen do
    fail (← unresolvedConstsError "generated rule of" gen)
  let _ ← inferTypeCore mode feR checkFuel 0 gen
  flushCaches
  match ← stripLams n gen with
  | none => fail (.internal "generated recursor: a rule of  is not a λ-telescope over the \
      recursor's prefix and the constructor's fields")
  | some (rbs, _) => do
    unless ← rbs.allM (fun b => do
        if ← constsResolveFFast feR b then pure !(← mentionsAnyConst pushed b)
        else pure false) do
      fail (← unresolvedConstsError "the domains of a generated rule of" gen)

def classRuleOk (mode : CheckMode) (feR : EnvV) (pushed : List Handle) (cvR : CValH)
    (n : Nat) (gen : Handle) : AM σ Handle := do
  classRuleCheck mode feR pushed cvR n gen
  pure gen

def classRulesOk (mode : CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (cvR : CValH)
    (c : Nat) : List ClassCtor → AM σ (List Handle)
  | [] => pure []
  | x :: xs => do
    let rlvls ← paramLevels cvR.levelParams
    match ← classGenRule g recCls cvGs rlvls c x with
    | none => fail (.invalid "generated recursor: the rule of  calls a class whose recursor \
        the stream omits (official: unknown constant)")
    | some gen => do
      let r ← classRuleOk mode feR pushed cvR (g.nP + g.slots.length + x.nF) gen
      let rs ← classRulesOk mode feR pushed g recCls cvGs cvR c xs
      pure (r :: rs)

def classRecsRulesOk (mode : CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) :
    List CValH → List Nat → AM σ (List (CValH × TargetMajor × List Handle))
  | cvG :: cvs, c :: cs => do
    let xs := g.ctors.getD c []
    let rhss ← classRulesOk mode feR pushed g recCls cvGs cvG c xs
    let m ← targetMajorAt g.cls c
    let rest ← classRecsRulesOk mode feR pushed g recCls cvGs cvs cs
    pure ((cvG, m, rhss) :: rest)
  | _, _ => pure []

def classStreamRecs (mode : CheckMode) (fe : EnvV) : List RecShape → AM σ (List CValH)
  | [] => pure []
  | rc :: rcs => do
    checkConstantVal mode fe rc.cvR false false false
    let cvs ← classStreamRecs mode fe rcs
    pure (rc.cvR :: cvs)

def classKeyCanon (params : List Handle) (k : ClassKey) : AM σ ClassKey := do
  let ds ← k.ds.mapM (targetCanonParams params)
  pure { k with ds := ds }

def classSeeds (ctx : NestCtx) (holes : List Handle) : List TargetMajor → AM σ (List (NestKey × Nat))
  | [] => pure []
  | m :: ms => do
    match m.member with
    | some _ => classSeeds ctx holes ms
    | none => do
      let sd ← nestSeedOf ctx holes m.ind m.lvls m.ds m.nPc
      let rest ← classSeeds ctx holes ms
      pure (sd :: rest)

def classKeyOf (nP : Nat) (params : List Handle) (k : ClassKey) : AM σ ClassKey := do
  let k2 ← classKeyCanon params k
  let closed ← k2.ds.allM fun x => do
    if (← bvarB coreWalkFuel x) != 0 then pure false
    else pure ((← fvarB coreWalkFuel x) ≤ nP)
  unless closed do
    fail (.invalid "target rec: the major's parameters mention more than the \
      recursor's parameters")
  pure k2

def checkBlockClasses (mode : CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle) :
    AM σ (ClassRead × List TargetMajor) := do
  match ← classRead p fe p.nP p.recs with
  | none => fail (.invalid "generated recursor: the recursor family is not of the generated \
      shape (official: invalid recursor)")
  | some rd => do
    let ks := ClassRead.classes rd.slots
    let keys ← ks.mapM (classKeyOf p.nP params)
    let ms ← classMajors mode fe p params keys
    if (List.range p.k).all (fun t => (ms.filter (·.member == some t)).length == 1) then
      pure (rd, ms)
    else
      fail (.invalid "generated recursor: the recursor family does not have exactly one \
        class per member (official: invalid recursor)")

def classFeR (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    EnvV × List (Handle × Option CInfoH) :=
  go 0 (cvGs.zip recCls) fe []
where
  go : Nat → List (CValH × Nat) → EnvV → List (Handle × Option CInfoH) →
      EnvV × List (Handle × Option CInfoH)
    | _, [], fe, prevs => (fe, prevs)
    | m, (cv, _) :: rest, fe, prevs =>
      let prev : Option CInfoH := none
      let fe2 := fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [])
      go (m + 1) rest fe2 (prevs ++ [(cv.name, prev)])

def genRecCheck (mode : CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    AM σ (EnvV × List (CValH × TargetMajor × List Handle)) := do
  targetRecPins p block
  let cvRis ← classStreamRecs mode fe p.recs
  if p.k == 0 then
    fail (.invalid "generated recursor: the block declares no family")
  if p.large then
    let nb := nestedBit || ms.any (·.member.isNone)
    unless ← blockLargeElimAllowed p nb do
      fail (.invalid "generated recursor: large eliminator on a block whose sort may be Prop \
        (official: elim_only_at_universe_zero)")
  let formers := p.formers
  let formerTys := formers.map (·.type)
  let ms2 ← classesNfs mode fe p formerTys tbl ms
  let ctors ← classesCtors mode fe p formerTys rd ms2 0 ms2
  unless (rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum do
    fail (.invalid "generated recursor: the recursors' prefix has a minor premise for no \
      constructor of a class (official: invalid recursor)")
  let formerTysC ← ms2.mapM (classFormerTy mode fe formers)
  let elim ← structElimLevel p.elim p.large
  let g0 : ClassGen := ⟨p.nP, params, ms2, formerTysC, rd.slots, ctors, elim, []⟩
  match ← g0.prefixBinders with
  | none => fail (.internal "generated recursor: recursor prefix")
  | some pre => do
    let g := { g0 with pre := pre }
    let cvGs ← classRecTysOk mode fe g p.k p.recs cvRis rd.recCls
    let (feR, prevs) := classFeR p cvGs rd.recCls fe
    bumpLGenN prevs.length
    let pushed := cvGs.map (·.name)
    flushCaches
    let out ← classRecsRulesOk mode feR pushed g rd.recCls cvGs cvGs rd.recCls
    let fe2 := (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feR).setFlags fe.natLit
      fe.strLit
    bumpLGenN (if prevs.isEmpty then 0 else 1)
    flushCaches
    pure (fe2, out)

end ConLecheX86.Model.Ind
