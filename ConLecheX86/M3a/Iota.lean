-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Cached.StateC
public import ConLecheX86.M3a.Shared
public import ConLecheX86.M3a.Asks
public import ConLecheX86.M3a.SubstL
public import ConLecheX86.M3c.PropPW

@[expose] public section

namespace ConLecheX86.Model

open ConLeche Red

/-! ## The major as the ι step reads it -/

/-- con-leche `MajorView` on handles: a spine headed by a stored constructor, with
the constructor's name, its level-list handle and record, or any other term. -/
inductive MajorViewH where
  | ctor (e : Handle) (cj usj : Handle) (cvj : CValH) (nP nF : Nat) (induct : Handle)
  | stuck (e : Handle)
deriving Repr, Inhabited

/-- The classified term. -/
def MajorViewH.expr : MajorViewH → Handle
  | .ctor e .. => e
  | .stuck e => e

/-- Is the term headed by a stored constructor? -/
def MajorViewH.isCtor : MajorViewH → Bool
  | .ctor .. => true
  | .stuck _ => false

/-- con-leche `ctorViewC fe e`. -/
def ctorViewH (fe : EnvV) (e : Handle) : RM MajorViewH := do
  match ← view (← appFn e) with
  | .const cj usj =>
    match ← Red.findC fe cj with
    | some (.ctorInfo cvj nP nF induct) => pure (.ctor e cj usj cvj nP nF induct)
    | _ => pure (.stuck e)
  | _ => pure (.stuck e)

/-! ## Small readers on handles (direct, not decode-based) -/

/-- con-leche `Expr.isNatSuccApp`: `app (const Nat.succ []) _`. -/
def isNatSuccAppH (e : Handle) : RM Bool := do
  match ← view e with
  | .app f _ =>
    match ← view f with
    | .const c us => do
      let n ← Red.lsLen us
      if n = 0 then pure (c == (← nameH natSuccName)) else pure false
    | _ => pure false
  | _ => pure false

/-- con-leche `ctorFamily fe.find? induct`. -/
def ctorFamilyH (fe : EnvV) (induct : Handle) : RM (Option (CValH × IndCapsH)) := do
  match ← Red.findC fe induct with
  | some (.indInfo cvT caps) => pure (some (cvT, caps))
  | _ => pure none

/-- con-leche `rulesNeverZero fe.find? rules`. -/
def rulesNeverZeroH (fe : EnvV) : List RecRuleH → RM Bool
  | rl :: _ => do
    match ← Red.findC fe rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match ← ctorFamilyH fe T with
      | some (_, caps) => pure caps.neverZero
      | none => pure false
    | _ => pure false
  | [] => pure false

/-- con-leche `recFireLevelCount rl cvjLps`. -/
def recFireLevelCountH (rl : RecRuleH) (cvjLps : List Handle) : Nat :=
  match rl.fire with
  | .nested lvls _ => lvls.length
  | .plain => cvjLps.length
  | .levels lvls => lvls.length

def iotaNoCertH (fe : EnvV) (isK : Bool) (induct : Handle) (n : Nat) : RM Bool := do
  if isK then pure true
  else
    match ← ctorFamilyH fe induct with
    | some (cvT, caps) => pure (caps.neverZero && cvT.lps.length == n)
    | none => pure false

/-- con-leche `etaRescueTable? tbl? ctor cvj cvT caps`: the level-parameter lists are
compared by handles (names are interned). -/
def etaRescueTableH (tbl? : Option ProjTableH) (ctor : Handle) (cvj cvT : CValH) (caps : IndCapsH) :
    Option ProjTableH :=
  match tbl? with
  | some tbl =>
    if caps.eta && tbl.ctor == ctor && cvj.lps == cvT.lps then some tbl
    else none
  | none => none

/-! ## Spines and ranges -/

/-- con-leche `spineArg args i`: the argument at `i`, `bvar 0` past the end. -/
def spineArgH (args : Array Handle) (i : Nat) : RM Handle :=
  if h : i < args.size then pure args[i] else Red.mkE (.bvar 0)

/-- con-leche `pushRange acc args i j` on handle arrays. -/
def pushRangeH (acc args : Array Handle) (i j : Nat) : Array Handle :=
  if h : i < j ∧ i < args.size then pushRangeH (acc.push args[i]) args (i + 1) j else acc
termination_by j - i

/-- con-leche `iotaVals args p margs q`: `args[0:p]` then `margs[q:]`. -/
def iotaValsH (args : Array Handle) (p : Nat) (margs : Array Handle) (q : Nat) : Array Handle :=
  pushRangeH (pushRangeH (Array.emptyWithCapacity (p + (margs.size - q))) args 0 p) margs q margs.size

/-- con-leche `projNodesI T b is`: the `.proj T i b` nodes, in order. -/
def projNodesH (T b : Handle) : List Nat → RM (List Handle)
  | [] => pure []
  | i :: rest => do
    let r ← Red.mkE (.proj T i b)
    let rs ← projNodesH T b rest
    pure (r :: rs)

/-- `Level.param p` for each name handle, in order (the `.plain` rule's comparand levels before
substitution, `cvj.levelParams.map Level.param`). -/
def paramLs : List Handle → RM (List Handle)
  | [] => pure []
  | p :: ps => do
    let h ← runW (·.mkLParam p)
    let hs ← paramLs ps
    pure (h :: hs)

/-- The miss path of `constTyAtM`: the stored type of the constant of the const node `kh`, at the
node's levels. An unknown constant gives up (con-leche `.internal`). -/
def constTyCompute (fe : EnvV) (kh : Handle) : RM Handle := do
  match ← view kh with
  | .const n us =>
    match ← Red.findC fe n with
    | some ci => do
      let usL ← lsView us
      instLPH ci.cv.lps usL ci.cv.type
    | none => throw .exhausted
  | _ => throw .exhausted

/-- The miss path of `ruleBodyAtM`: the rule of constructor `j` of the stored recursor `c`, its
right-hand side's body under its `rP + nfields` λs, at the levels `us`. A missing recursor or rule
gives up (con-leche `.internal`). -/
def ruleBodyCompute (fe : EnvV) (key : Handle × Handle × Handle) : RM Handle := do
  let (c, j, us) := key
  match ← Red.findC fe c with
  | some (.recInfo cv _ rP _ rules) =>
    match rules.find? (fun r' => r'.ctor == j) with
    | some rl => do
      let b ← readS (lamBodyS · (rP + rl.nfields) rl.rhs)
      let usL ← lsView us
      instLPH cv.lps usL b
    | none => throw .exhausted
  | _ => throw .exhausted

/-! ## The ι cone -/

def putWhnfM (fe : EnvV) (eager : Bool) (k v : Handle) : RM Unit := do
  freshH fe k
  modify fun s =>
    if s.store.resBit k then s.xPut k fun x => if eager then { x with whnfE := some v } else { x with whnfP := some v }
    else if !fe.ovl.isEmpty then s.putLRaw (Slot.sid eager .whnf) k v
    else s

/-- **The constructor form `c` of the literal `e = n` is known to go back to it**: at a number of more than one word that `Nat.succ` is allowed to compute (its size
is not refused), `e` is kept as the head normal form of `c`. con-leche keeps nothing here; its `whnf` answers the same. -/
def keepLongH (fe : EnvV) (eager : Bool) (n : Nat) (c e : Handle) : RM Unit := do
  let s ← get
  if 2 ^ 64 ≤ n ∧ Cached.natSizeBytes n ≤ s.maxNatSize then putWhnfM fe eager c e else pure ()

/-- con-leche `litToCtorIfNatI`: a `Nat` literal as its constructor form (when
`Nat` literals are expandable here); of a long number the way back is kept (`keepLongH`). -/
def litToCtorIfNatH (fe : EnvV) (eager : Bool) (e : Handle) : RM Handle := do
  match ← view e with
  | .natLit n =>
    if ← Red.natLitH fe then do
      let c ← natLitToCtor n
      keepLongH fe eager n c e
      pure c
    else pure e
  | _ => pure e

/-- con-leche `iotaCertsFullIAux`: each argument inferred at the FULL grade and
compared with its binder's domain, the consumed arguments kept in `acc` and substituted into each
domain; a raw `bvar` body substitutes the accumulator and re-enters. -/
def iotaCertsFullHAux (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) :
    Handle → List Handle → List Handle → RM Bool
  | _, _, [] => pure true
  | ty, acc, arg :: rest => do
    match ← view ty with
    | .forallE dom body => do
      let dom' ← instListH dom acc
      let ta ← k.infer d arg
      if ← k.defeq d ta dom' then
        iotaCertsFullHAux fe eager k d body (arg :: acc) rest
      else pure false
    | .bvar _ =>
      match acc with
      | [] => pure false
      | _ :: _ => do
        let ty' ← instListH ty acc
        iotaCertsFullHAux fe eager k d ty' [] (arg :: rest)
    | _ => pure false
termination_by _ acc args => 2 * args.length + acc.length

/-- con-leche `iotaCertsFullI`, at the empty accumulator. -/
def iotaCertsFullH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (ty : Handle)
    (args : List Handle) : RM Bool :=
  iotaCertsFullHAux fe eager k d ty [] args

/-- con-leche `iotaIndexOkI`: where the recursor has indices, the residual of the
constructor's telescope along the major's spine agrees, past the `cnP` parameters, with the
recursor's index arguments. -/
def iotaIndexOkH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (mI rP cnP : Nat)
    (tyCtor : Handle) (margs idx : List Handle) : RM Bool :=
  if mI = rP then pure true
  else do
    match ← piResidualH tyCtor margs with
    | some residual => do
      let resArgs ← appArgs residual
      defEqListH fe eager k d (resArgs.drop cnP) idx
    | none => pure false

def majorIsProofH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (rules : List RecRuleH)
    (m : Handle) : RM Bool := do
  if ← rulesNeverZeroH fe rules then pure false
  else do
    let pw ← M3c.proofPWLH fe m
    if M3c.notPWO pw then pure false
    else if M3c.isPWO pw then pure true
    else do
      let t ← asks (k.inferIO d m)
      isPropTypeH fe eager k d t

def formerNeverZeroH (_fe : EnvV) (_eager : Bool) (k : KnotH) (d : Nat) (cvT : CValH) (caps : IndCapsH)
    (us : List Handle) : RM Bool := do
  match ← formerResSortH cvT.type with
  | some s => do
    let s' ← substLH cvT.lps us s
    zeronessNeverD s'
  | none => do
    let ty ← instLPH cvT.lps us cvT.type
    let o ← formerSortLoopH k d (caps.nparams + caps.nIdx) ty
    match o with
    | some s => zeronessNeverD s
    | none => pure false

/-- con-leche `iotaCase3I` at `find? = fe.find?` (the only argument CoreC passes):
not K, and the constructor's family may be `Prop` at the comparand levels `us`. -/
def iotaCase3H (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (isK : Bool) (induct : Handle)
    (us : List Handle) : RM Bool :=
  if isK then pure false else do
  match ← ctorFamilyH fe induct with
  | some (cvT, caps) =>
    if cvT.lps.length == us.length then do
      let nz ← formerNeverZeroH fe eager k d cvT caps us
      pure !nz
    else pure true
  | none => pure true

/-- con-leche `pinArgsI`: each nested-rule pin at the recursor's levels and leading
arguments (`lps` name handles, `us` level handles). -/
def pinArgsH (lps us : List Handle) (args : List Handle) (t : Nat) : List Handle → RM (List Handle)
  | [] => pure []
  | p :: ps => do
    let pi ← instLPH lps us p
    let r ← instSpineH args t pi
    let rs ← pinArgsH lps us args t ps
    pure (r :: rs)

/-- **con-leche `majorToCtorI`**: the major classified; where it is no constructor
application and the recursor has a single rule, the two rescues: K (the parameters-only
constructor application fabricated from the major's io type, its io type compared with the major's,
proof irrelevance), and η (the constructor applied to the major's projections, no certificate), which a
structure-like family's projection table alone decides, a proposition included. -/
def majorToCtorH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (_recName : Handle) (isK : Bool)
    (rules : List RecRuleH) (major : Handle) : RM MajorViewH := do
  let v ← ctorViewH fe major
  if v.isCtor then pure v else
  match rules with
  | [rl] =>
    match ← Red.findC fe rl.ctor with
    | some (.ctorInfo cvj cnP _cnF T) =>
      match ← Red.findC fe T with
      | some (.indInfo cvT caps) =>
        if isK = true then do
          let tmaj₀ ← asks (k.inferIO d major)
          let tmaj ← k.whnf d tmaj₀
          match ← view (← appFn tmaj) with
          | .const T' ust => do
            let nust ← Red.lsLen ust
            if T' == T ∧ cvj.lps.length = nust then do
              let margs ← appArgs tmaj
              if cnP ≤ margs.length then do
                let h ← Red.mkE (.const rl.ctor ust)
                let fab ← mkAppN h (margs.take cnP)
                if ← fabGuardD d fab major then do
                  let tfab ← k.inferIO d fab
                  if ← k.defeq d tmaj tfab then
                    if ← proofIrrelH fe eager k d fab major then ctorViewH fe fab
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)
        else do
          let tbl? ← findTable fe T
          match etaRescueTableH tbl? rl.ctor cvj cvT caps with
          | some tbl => do
            let tmaj₀ ← asks (k.inferIO d major)
            let tmaj ← k.whnf d tmaj₀
            match ← view (← appFn tmaj) with
            | .const T' ust => do
              let margs ← appArgs tmaj
              let ustL ← lsView ust
              if T' == T ∧ margs.length = tbl.numParams ∧ ustL.length = cvT.lps.length then do
                let projs ← projNodesH T major (List.range tbl.numFields)
                let h ← Red.mkE (.const tbl.ctor ust)
                let fab ← mkAppN h (margs ++ projs)
                if ← fabGuardD d fab major then ctorViewH fe fab
                else pure (.stuck major)
              else pure (.stuck major)
            | _ => pure (.stuck major)
          | none => pure (.stuck major)
      | _ => pure (.stuck major)
    | _ => pure (.stuck major)
  | _ => pure (.stuck major)

/-- **con-leche `prepareMajorI`**: at a K recursor the rescue on the raw major
only; elsewhere the rescue on the raw major first, and only if it gives no constructor (or `Nat.succ x`)
and the major is not a proof: whnf, a `Nat` literal's constructor form, rescue. -/
def prepareMajorH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (recName : Handle) (isK : Bool)
    (rules : List RecRuleH) (major : Handle) : RM MajorViewH := do
  if isK then majorToCtorH fe eager k d recName isK rules major
  else do
    let vE ← majorToCtorH fe eager k d recName isK rules major
    let succ ← if vE.isCtor then isNatSuccAppH vE.expr else pure false
    if vE.isCtor && !succ then pure vE
    else if ← majorIsProofH fe eager k d rules vE.expr then pure vE
    else do
      let major₀ ← k.whnf d vE.expr
      let major₁ ← litToCtorIfNatH fe eager major₀
      majorToCtorH fe eager k d recName isK rules major₁

/-- **The ι step** at the stored recursor `c` (its record
`cv mI rP isK rules`, found by the caller) at the level list `us` on the spine's argument array `args` (at least `mI + 1` long): the
reduct, or `none`. The certificate block (case 2 by the stored facts, else case 3's level,
parameter, telescope and index checks) is run as at `.verified`. -/
def iotaRecH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH)
    (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (args : Array Handle) :
    RM (Option Handle) := do
  if (peelPisS (← get).store (mI + 1) cv.type).isSome = true then do
    match ← prepareMajorH fe eager k d c isK rules (← spineArgH args mI) with
    | .ctor major cj usj cvj cnP _ induct =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl => do
        let margs ← appArgsArr major
        if margs.size = cnP + rl.nfields then do
          let ok ← (do
            if ← iotaNoCertH fe isK induct (recFireLevelCountH rl cvj.lps) then
              pure true
            else do
              let usL ← lsView us
              let cmpLvls : List Handle ←
                match rl.fire with
                | .nested lvls _ => substLsH cv.lps usL lvls
                | .plain => do substLsH cv.lps usL (← paramLs cvj.lps)
                | .levels lvls => substLsH cv.lps usL lvls
              if ← asks (iotaCase3H fe eager k d isK induct cmpLvls) then do
                let oL ← isEquivListLH (← lsView usj) cmpLvls
                if ← fueled oL then do
                  let argsL := args.toList.take (mI + 1)
                  let margsL := margs.toList
                  let cmpArgs : List Handle ←
                    match rl.fire with
                    | .nested _ pins => pinArgsH cv.lps usL (argsL.take rP) (rP - 1) pins
                    | .plain => pure (argsL.take cnP)
                    | .levels _ => pure (argsL.take cnP)
                  if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then do
                    let tyCtor ← constTyAtFH fe (constTyCompute fe) (← Red.mkE (.const cj usj))
                    if ← iotaCertsFullH fe eager k d tyCtor margsL then
                      iotaIndexOkH fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
                    else pure false
                  else pure false
                else pure false
              else pure true)
          if ok then do
            let body ← ruleBodyAtH fe (ruleBodyCompute fe) (c, cj, us)
            let r ← instRev body (iotaValsH args (min rP (mI + 1)) margs cnP)
            pure (some r)
          else pure none
        else pure none
      | none => pure none
    | .stuck _ => pure none
  else pure none

/-- con-leche `iotaRecAtI`: the ι step at a spine `e`, a stored recursor at its
own number of levels applied to exactly `mI + 1` arguments. -/
def iotaRecAtH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (e : Handle) :
    RM (Option Handle) := do
  match ← view (← appFn e) with
  | .const c us =>
    match ← Red.findC fe c with
    | some (.recInfo cv mI rP isK rules) =>
      let na ← numArgs e
      let nus ← Red.lsLen us
      if na = mI + 1 ∧ nus = cv.lps.length then
        iotaRecH fe eager k d c us cv mI rP isK rules (← appArgsArr e)
      else pure none
    | _ => pure none
  | _ => pure none

end ConLecheX86.Model
