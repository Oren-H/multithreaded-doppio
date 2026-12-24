-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Env
public import ConLeche.Kernel.DeclCheck
public import ConLeche.Kernel.Basis

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## Lockstep comparison of a handle with a pinned tree (work bounded by the tree) -/

namespace Store

/-- A name handle against a name, in lockstep from the last component (no allocation; the work is
bounded by the shorter of the two chains, and a mismatch in the last component stops at once). -/
def pinEqN (st : Store) (h : Handle) : Name → Bool
  | .anonymous => match st.viewN? h with
    | some .anonymous => true
    | _ => false
  | .str p s => match st.viewN? h with
    | some (.str a b) => st.viewS? b == some s && pinEqN st a p
    | _ => false
  | .num p k => match st.viewN? h with
    | some (.num a j) => j == k && pinEqN st a p
    | _ => false

/-- A level handle against a pinned level, in lockstep. -/
def pinEqL (st : Store) (h : Handle) : Level → Bool
  | .zero => match st.viewL? h with
    | some .zero => true
    | _ => false
  | .succ u => match st.viewL? h with
    | some (.succ a) => pinEqL st a u
    | _ => false
  | .max u v => match st.viewL? h with
    | some (.max a b) => pinEqL st a u && pinEqL st b v
    | _ => false
  | .imax u v => match st.viewL? h with
    | some (.imax a b) => pinEqL st a u && pinEqL st b v
    | _ => false
  | .param n => match st.viewL? h with
    | some (.param a) => st.pinEqN a n
    | _ => false

/-- A list of level handles against a list of pinned levels, in lockstep. -/
def pinEqLList (st : Store) : List Handle → List Level → Bool
  | [], [] => true
  | h :: hs, u :: us => st.pinEqL h u && pinEqLList st hs us
  | _, _ => false

/-- A LEVEL LIST handle against a list of pinned levels. -/
def pinEqLs (st : Store) (h : Handle) (us : List Level) : Bool :=
  match st.viewLs? h with
  | some hs => st.pinEqLList hs us
  | none => false

/-- An expression handle against a pinned term, in lockstep: stops at the first node that differs, so the
work is bounded by the pinned term's size. -/
def pinEqE (st : Store) (h : Handle) : Expr → Bool
  | .bvar i => match st.viewE? h with
    | some (.bvar j) => j == i
    | _ => false
  | .fvar i t => match st.viewE? h with
    | some (.fvar j a) => numIn st.ctx h j == i && pinEqE st a t
    | _ => false
  | .sort u => match st.viewE? h with
    | some (.sort a) => st.pinEqL a u
    | _ => false
  | .const n us => match st.viewE? h with
    | some (.const a b) => st.pinEqN a n && st.pinEqLs b us
    | _ => false
  | .app f x => match st.viewE? h with
    | some (.app a b) => pinEqE st a f && pinEqE st b x
    | _ => false
  | .lam t b => match st.viewE? h with
    | some (.lam a c) => pinEqE st a t && pinEqE st c b
    | _ => false
  | .forallE t b => match st.viewE? h with
    | some (.forallE a c) => pinEqE st a t && pinEqE st c b
    | _ => false
  | .letE t v b => match st.viewE? h with
    | some (.letE a c d) => pinEqE st a t && pinEqE st c v && pinEqE st d b
    | _ => false
  | .lit (.natVal v) => match st.viewE? h with
    | some (.natLit w) => w == v
    | _ => false
  | .lit (.strVal s) => match st.viewE? h with
    | some (.strLit a) => if a < byteMark then st.decodeS a == some s else false
    | _ => false
  | .lit (.byteArrayVal b) => match st.viewE? h with
    | some (.strLit a) => if a < byteMark then false else st.decodeB (a - byteMark) == some b
    | _ => false
  | .proj n i e => match st.viewE? h with
    | some (.proj a j b) => st.pinEqN a n && j == i && pinEqE st b e
    | _ => false

/-- The names of a block's members, decoded. -/
def blockNames (st : Store) (block : List CInfoH) : Option (List Name) :=
  block.mapM fun c => st.decodeN c.cv.name

end Store

def matchesPinH (st : Store) (cv : CValH) (pin : ConstantVal) : Bool :=
  st.pinEqN cv.name pin.name && st.decNs cv.lps == some pin.levelParams && st.pinEqE cv.type pin.type

def beqPH (st : Store) (n : Name) (ps : List Name) (ty : Handle) (b : ConstantVal) : Bool :=
  n == b.name && ps == b.levelParams && st.pinEqE ty b.type

/-! ## The environment read by a con-leche name constant -/

/-- **The record of a con-leche NAME constant in the view** (con-leche's `find?`): the overlay first, then
the table, newest first, the first record whose decoded name is `N`. A SCAN: acceptable here ONLY as a model
of a cold check (a few calls per input, at reserved names); the machine form reads the declaration word of
the name's well-known name handle (`EnvV.findV`). -/
def findN (st : Store) (V : EnvV) (N : Name) : Option CInfoH :=
  (V.ovl ++ V.base.consts.toList.reverse).find? fun c => st.pinEqN c.cv.name N

/-- `| some (.indInfo cv _) => matchesPin cv pin | _ => false`. -/
def indPinH (st : Store) (o : Option CInfoH) (pin : ConstantVal) : Bool :=
  match o with
  | some (.indInfo cv _) => matchesPinH st cv pin
  | _ => false

/-- `| some (.ctorInfo cv nP nF _) => matchesPin cv pin | _ => false` (con-leche writes the two counts as
literals). -/
def ctorPinH (st : Store) (nP nF : Nat) (o : Option CInfoH) (pin : ConstantVal) : Bool :=
  match o with
  | some (.ctorInfo cv a b _) => a == nP && b == nF && matchesPinH st cv pin
  | _ => false

/-- `| some (.recInfo cv mI rP _ _) => matchesPin cv pin | _ => false` (literals in con-leche). -/
def recPinH (st : Store) (mI rP : Nat) (o : Option CInfoH) (pin : ConstantVal) : Bool :=
  match o with
  | some (.recInfo cv a b _ _) => a == mI && b == rP && matchesPinH st cv pin
  | _ => false

/-- `| some (.axiomInfo cv) => matchesPin cv pin | _ => false`. -/
def axPinH (st : Store) (o : Option CInfoH) (pin : ConstantVal) : Bool :=
  match o with
  | some (.axiomInfo cv) => matchesPinH st cv pin
  | _ => false

/-! ## 2. The reserved names -/

/-- `basisNameHit` on the members' decoded names. -/
def basisNameHitN (ns : List Name) : Option BasisKind :=
  [BasisKind.eqK, .natK, .emptyK, .falseK].find? fun k => k.decls.map (·.name) == ns

/-- **`basisNamesOk` on handles.** Names only, except on a basis-name hit of a block: then the block is
decoded and con-leche's `pinListOk` runs on it against the pinned block. Gives up only where a decode fails. -/
def basisNamesOkH (st : Store) : DeclH → Option Bool
  | .indDecl block _ => do
    let ns ← st.blockNames block
    match basisNameHitN ns with
    | some kind => do
      let blk ← block.mapM st.decCI
      pure (pinListOk blk kind.decls)
    | none => pure (ns.all fun n => !reservedBasisNames.contains n)
  | .axiomDecl cv => do
    let n ← st.decodeN cv.name
    pure (n == quotSoundName || !reservedBasisNames.contains n)
  | .quotDecl _ _ => pure true
  | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. => do
    let n ← st.decodeN cv.name
    pure !reservedBasisNames.contains n

/-! ## 3. The literal names' shapes -/

def litShapeOkH (st : Store) (cv : CValH) : Option Bool := do
  let n ← st.decodeN cv.name
  if litName n then
    let v ← st.decCV cv
    pure (litShapeOk (.axiomInfo v))
  else pure true

/-! ## 4. The pinned axioms and their environments -/

def stdAxiomOkH (st : Store) (V : EnvV) (cv : CValH) : Bool :=
  if st.pinEqN cv.name propextName then
    (findN st V eqName).isSome &&
    indPinH st (findN st V iffName) iffA.toConstantVal &&
    ctorPinH st 2 2 (findN st V iffIntroName) iffIntroA.toConstantVal &&
    recPinH st 4 4 (findN st V iffRecName) iffRecA.toConstantVal &&
    matchesPinH st cv propextA
  else if st.pinEqN cv.name choiceName then
    indPinH st (findN st V nonemptyName) nonemptyA.toConstantVal &&
    ctorPinH st 1 1 (findN st V nonemptyIntroName) nonemptyIntroA.toConstantVal &&
    recPinH st 3 3 (findN st V nonemptyRecName) nonemptyRecA.toConstantVal &&
    matchesPinH st cv choiceA
  else false

/-- **`trustCompilerOkF` on handles.** -/
def trustCompilerOkH (st : Store) (V : EnvV) (cv : CValH) : Bool :=
  indPinH st (findN st V trueName) trueCvA &&
  ctorPinH st 0 0 (findN st V trueIntroName) trueIntroCvA &&
  matchesPinH st cv trustCompilerA

def reduceStoredOkH (st : Store) (V : EnvV) (c : Name) : Bool :=
  axPinH st (findN st V c) (reduceOpCvA c)

/-- **`reduceElemOkF` on handles.** -/
def reduceElemOkH (st : Store) (V : EnvV) (c : Name) : Bool :=
  if c = reduceNatName then indPinH st (findN st V natName) natA.toConstantVal
  else indPinH st (findN st V boolName) boolCvA

def ofReduceAxOkH (st : Store) (V : EnvV) (cv : CValH) : Bool :=
  let isNat := st.pinEqN cv.name ofReduceNatName
  let c := if isNat then reduceNatName else reduceBoolName
  (findN st V eqName).isSome &&
  reduceElemOkH st V c &&
  reduceStoredOkH st V c &&
  matchesPinH st cv (if isNat then ofReduceNatA else ofReduceBoolA)

/-! ## 5. The quotient package -/

def quotPinHitAtH (st : Store) (pin : ConstantInfo) (cv : CValH) : Option Bool := do
  let n ← st.decodeN cv.name
  let ps ← st.decNs cv.lps
  pure (Name.nodup ps && ps.length == pin.toConstantVal.levelParams.length &&
    beqPH st n ps cv.type (pin.toConstantVal.atLps ps))

/-- **`quotLifted k cv` on handles.** -/
def quotLiftedH (st : Store) (k : QuotKind) (cv : CValH) : Option Bool :=
  match k with
  | .type | .sound => quotPinHitAtH st (quotPinOf true k) cv
  | _ => some false

/-- **`quotPinHit k cv` on handles.** -/
def quotPinHitH (st : Store) (k : QuotKind) (cv : CValH) : Option Bool := do
  let b ← quotLiftedH st k cv
  quotPinHitAtH st (quotPinOf b k) cv

/-- **`quotPredsOk find? k` on handles**, `find?` read as `findN st V` (only whether a record is there). -/
def quotPredsOkH (st : Store) (V : EnvV) (k : QuotKind) : Bool :=
  let hasEq := (findN st V eqName).isSome
  let hasQ := (findN st V quotName).isSome
  let hasM := (findN st V quotMkName).isSome
  match k with
  | .type => hasEq
  | .ctor => hasQ
  | .lift => hasEq && hasQ && hasM
  | .ind => hasQ && hasM
  | .sound => hasEq && hasQ && hasM

/-- **`quotStoredLifted find?` on handles**: the stored `Quot`'s value against the lifted pin at its names. -/
def quotStoredLiftedH (st : Store) (V : EnvV) : Option Bool :=
  match findN st V quotName with
  | some c => do
    let n ← st.decodeN c.cv.name
    let ps ← st.decNs c.cv.lps
    pure (beqPH st n ps c.cv.type ((quotAOf true).toConstantVal.atLps ps))
  | none => some false

/-- **`quotFormOk find? k cv` on handles.** -/
def quotFormOkH (st : Store) (V : EnvV) (k : QuotKind) (cv : CValH) : Option Bool :=
  match k with
  | .sound => do
    let a ← quotStoredLiftedH st V
    let b ← quotLiftedH st .sound cv
    pure (a == b)
  | _ => some true

/-! ## Tree interns (for the small pinned terms only: a tree is walked as a tree) -/

/-- Intern a list, element by element, threading the store. -/
def internListT {α β : Type} (f : Store → α → Option (β × Store)) : Store → List α → Option (List β × Store)
  | st, [] => some ([], st)
  | st, a :: as => do
    let (b, st₁) ← f st a
    let (bs, st₂) ← internListT f st₁ as
    pure (b :: bs, st₂)

/-- Intern a name. -/
def internNameT (st : Store) : Name → Option (Handle × Store)
  | .anonymous => st.mkNAnon
  | .str p s => do
    let (ph, st₁) ← internNameT st p
    let (sh, st₂) ← st₁.internS s
    st₂.mkNStr ph sh
  | .num p k => do
    let (ph, st₁) ← internNameT st p
    st₁.mkNNum ph k

/-- Intern a level. -/
def internLevelT (st : Store) : Level → Option (Handle × Store)
  | .zero => st.mkLZero
  | .succ u => do
    let (a, st₁) ← internLevelT st u
    st₁.mkLSucc a
  | .max u v => do
    let (a, st₁) ← internLevelT st u
    let (b, st₂) ← internLevelT st₁ v
    st₂.mkLMax a b
  | .imax u v => do
    let (a, st₁) ← internLevelT st u
    let (b, st₂) ← internLevelT st₁ v
    st₂.mkLIMax a b
  | .param n => do
    let (a, st₁) ← internNameT st n
    st₁.mkLParam a

/-- Intern a list of levels as a LEVEL LIST node. -/
def internLsT (st : Store) (us : List Level) : Option (Handle × Store) := do
  let (hs, st₁) ← internListT internLevelT st us
  st₁.internLs hs

/-- Intern a term (a TREE walk: for the small pinned terms only). -/
def internExprT (st : Store) : Expr → Option (Handle × Store)
  | .bvar i => st.mkBVar i
  | .fvar _ _ => none
  | .sort u => do
    let (a, st₁) ← internLevelT st u
    st₁.mkSort a
  | .const n us => do
    let (a, st₁) ← internNameT st n
    let (b, st₂) ← internLsT st₁ us
    st₂.mkConst a b
  | .app f x => do
    let (a, st₁) ← internExprT st f
    let (b, st₂) ← internExprT st₁ x
    st₂.mkApp a b
  | .lam t b => do
    let (a, st₁) ← internExprT st t
    let (c, st₂) ← internExprT st₁ b
    st₂.mkLam a c
  | .forallE t b => do
    let (a, st₁) ← internExprT st t
    let (c, st₂) ← internExprT st₁ b
    st₂.mkForallE a c
  | .letE t v b => do
    let (a, st₁) ← internExprT st t
    let (c, st₂) ← internExprT st₁ v
    let (d, st₃) ← internExprT st₂ b
    st₃.mkLetE a c d
  | .lit (.natVal v) => st.mkNatLit v
  | .lit (.strVal s) => do
    let (a, st₁) ← st.internS s
    st₁.mkStrLit a
  | .lit (.byteArrayVal b) => do
    let (a, st₁) ← st.internB b
    st₁.mkByteLit a
  | .proj n i e => do
    let (a, st₁) ← internNameT st n
    let (b, st₂) ← internExprT st₁ e
    st₂.mkProj a i b

/-- Intern a constant value. -/
def internCVT (st : Store) (cv : ConstantVal) : Option (CValH × Store) := do
  let (n, st₁) ← internNameT st cv.name
  let (ps, st₂) ← internListT internNameT st₁ cv.levelParams
  let (t, st₃) ← internExprT st₂ cv.type
  pure (⟨n, ps, t⟩, st₃)

/-- Intern a firing mode. -/
def internFireT (st : Store) : RecRuleFire → Option (RecRuleFireH × Store)
  | .plain => some (.plain, st)
  | .nested lv ps => do
    let (a, st₁) ← internListT internLevelT st lv
    let (b, st₂) ← internListT internExprT st₁ ps
    pure (.nested a b, st₂)
  | .levels lv => do
    let (a, st₁) ← internListT internLevelT st lv
    pure (.levels a, st₁)

/-- Intern a recursor rule. -/
def internRuleT (st : Store) (r : RecRule) : Option (RecRuleH × Store) := do
  let (c, st₁) ← internNameT st r.ctor
  let (f, st₂) ← internFireT st₁ r.fire
  let (x, st₃) ← internExprT st₂ r.rhs
  pure (⟨c, r.nfields, f, x⟩, st₃)

/-- Intern an inductive's capabilities. -/
def internCapsT (st : Store) (c : IndCaps) : Option (IndCapsH × Store) := do
  let (a, st₁) ← internListT internNameT st c.all
  let (b, st₂) ← internListT internNameT st₁ c.ctors
  pure (⟨c.eta, a, c.nparams, c.nIdx, b, c.neverZero, c.flags⟩, st₂)

/-- Intern a constant record. -/
def internCIT (st : Store) : ConstantInfo → Option (CInfoH × Store)
  | .axiomInfo v => do
    let (a, st₁) ← internCVT st v
    pure (.axiomInfo a, st₁)
  | .defnInfo v x h => do
    let (a, st₁) ← internCVT st v
    let (b, st₂) ← internExprT st₁ x
    pure (.defnInfo a b h, st₂)
  | .thmInfo v => do
    let (a, st₁) ← internCVT st v
    pure (.thmInfo a, st₁)
  | .indInfo v c => do
    let (a, st₁) ← internCVT st v
    let (b, st₂) ← internCapsT st₁ c
    pure (.indInfo a b, st₂)
  | .ctorInfo v nP nF T => do
    let (a, st₁) ← internCVT st v
    let (b, st₂) ← internNameT st₁ T
    pure (.ctorInfo a nP nF b, st₂)
  | .recInfo v mI rP isK rs => do
    let (a, st₁) ← internCVT st v
    let (b, st₂) ← internListT internRuleT st₁ rs
    pure (.recInfo a mI rP isK b, st₂)

def quotAtH (st : Store) (k : QuotKind) (cv : CValH) : Option (CInfoH × Store) := do
  let b ← quotLiftedH st k cv
  let ps ← st.decNs cv.lps
  internCIT st ((quotPinOf b k).atLps ps)

end ConLecheX86.Model
