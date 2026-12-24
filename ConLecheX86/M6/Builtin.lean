-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M4a.Names
public import ConLecheX86.M1.Encode
public import ConLeche.Kernel.Basis
public import ConLeche.Kernel.Checker

@[expose] public section

namespace ConLecheX86.Model.Builtin

open ConLeche ConLecheX86.Model

/-! ## Encoding con-leche's records into M4a's record forms -/

/-- A list of names, each by `encodeN`. -/
def encodeNs (st : Store) : List Name → Option (List Handle × Store)
  | [] => some ([], st)
  | n :: ns => do
    let (h, st) ← st.encodeN n
    let (hs, st) ← encodeNs st ns
    pure (h :: hs, st)

/-- A list of levels, each by `encodeL` (no list node). -/
def encodeLvls (st : Store) : List Level → Option (List Handle × Store)
  | [] => some ([], st)
  | u :: us => do
    let (h, st) ← st.encodeL u
    let (hs, st) ← encodeLvls st us
    pure (h :: hs, st)

/-- A list of terms, each by `encodeE`. -/
def encodeEs (st : Store) : List Expr → Option (List Handle × Store)
  | [] => some ([], st)
  | e :: es => do
    let (h, st) ← st.encodeE e
    let (hs, st) ← encodeEs st es
    pure (h :: hs, st)

/-- `ConstantVal`: name, level-parameter names, type. -/
def encodeCV (st : Store) (cv : ConstantVal) : Option (CValH × Store) := do
  let (n, st) ← st.encodeN cv.name
  let (ps, st) ← encodeNs st cv.levelParams
  let (t, st) ← st.encodeE cv.type
  pure (⟨n, ps, t⟩, st)

/-- `RecRuleFire`. -/
def encodeFire (st : Store) : RecRuleFire → Option (RecRuleFireH × Store)
  | .plain => some (.plain, st)
  | .nested lv ps => do
    let (hl, st) ← encodeLvls st lv
    let (hp, st) ← encodeEs st ps
    pure (.nested hl hp, st)
  | .levels lv => do
    let (hl, st) ← encodeLvls st lv
    pure (.levels hl, st)

/-- `RecRule`: constructor name, field count, firing mode, right-hand side. -/
def encodeRule (st : Store) (r : RecRule) : Option (RecRuleH × Store) := do
  let (c, st) ← st.encodeN r.ctor
  let (f, st) ← encodeFire st r.fire
  let (x, st) ← st.encodeE r.rhs
  pure (⟨c, r.nfields, f, x⟩, st)

/-- A list of rules. -/
def encodeRules (st : Store) : List RecRule → Option (List RecRuleH × Store)
  | [] => some ([], st)
  | r :: rs => do
    let (h, st) ← encodeRule st r
    let (hs, st) ← encodeRules st rs
    pure (h :: hs, st)

/-- `IndCaps`. -/
def encodeCaps (st : Store) (c : IndCaps) : Option (IndCapsH × Store) := do
  let (al, st) ← encodeNs st c.all
  let (cs, st) ← encodeNs st c.ctors
  pure ({ eta := c.eta, all := al, nparams := c.nparams, nIdx := c.nIdx, ctors := cs,
          neverZero := c.neverZero, flags := c.flags }, st)

/-- `ConstantInfo`. -/
def encodeCI (st : Store) : ConstantInfo → Option (CInfoH × Store)
  | .axiomInfo v => do let (hv, st) ← encodeCV st v; pure (.axiomInfo hv, st)
  | .defnInfo v x h => do
    let (hv, st) ← encodeCV st v; let (hx, st) ← st.encodeE x; pure (.defnInfo hv hx h, st)
  | .thmInfo v => do let (hv, st) ← encodeCV st v; pure (.thmInfo hv, st)
  | .indInfo v c => do
    let (hv, st) ← encodeCV st v; let (hc, st) ← encodeCaps st c; pure (.indInfo hv hc, st)
  | .ctorInfo v nP nF T => do
    let (hv, st) ← encodeCV st v; let (hT, st) ← st.encodeN T; pure (.ctorInfo hv nP nF hT, st)
  | .recInfo v mI rP isK rs => do
    let (hv, st) ← encodeCV st v; let (hr, st) ← encodeRules st rs; pure (.recInfo hv mI rP isK hr, st)

/-- A block of constants. -/
def encodeCIs (st : Store) : List ConstantInfo → Option (List CInfoH × Store)
  | [] => some ([], st)
  | c :: cs => do
    let (h, st) ← encodeCI st c
    let (hs, st) ← encodeCIs st cs
    pure (h :: hs, st)

/-- One certificate statement: the hypotheses, then the equation. -/
def encodeStmt (st : Store) (s : List Expr × Expr) : Option ((List Handle × Handle) × Store) := do
  let (hs, st) ← encodeEs st s.1
  let (e, st) ← st.encodeE s.2
  pure ((hs, e), st)

/-- A list of certificate statements. -/
def encodeStmts (st : Store) : List (List Expr × Expr) → Option (List (List Handle × Handle) × Store)
  | [] => some ([], st)
  | s :: ss => do
    let (h, st) ← encodeStmt st s
    let (hs, st) ← encodeStmts st ss
    pure (h :: hs, st)

/-- The lists of statements of several operations. -/
def encodeStmtss (st : Store) : List Name → Option (List (List (List Handle × Handle)) × Store)
  | [] => some ([], st)
  | c :: cs => do
    let (h, st) ← encodeStmts st (divModCertStmts c)
    let (hs, st) ← encodeStmtss st cs
    pure (h :: hs, st)

/-- A list of blocks. -/
def encodeBlocks (st : Store) : List (List ConstantInfo) → Option (List (List CInfoH) × Store)
  | [] => some ([], st)
  | b :: bs => do
    let (h, st) ← encodeCIs st b
    let (hs, st) ← encodeBlocks st bs
    pure (h :: hs, st)

/-! ## The built-in data and `biInitH` -/

/-- The basis kinds in their order in `WK.basis`. -/
def basisKinds : List BasisKind := [.eqK, .natK, .emptyK, .falseK, .quotK]

/-- The lifted quotient forms (`quotPinOf true` at `Quot` and `Quot.sound`). -/
def quotLiftedPins : List ConstantInfo := [quotAOf true, quotSoundAOf true]

/-- **The built-in handles** (the machine: the state block's `S_WK_*` words and the tables they point to). -/
structure WK where
  /-- the well-known names (M4a's `Wk`, indexed by `WkN.idx`) -/
  names : Wk
  /-- the anonymous name -/
  nAnon : Handle
  /-- the zero level -/
  lZero : Handle
  /-- the five basis blocks, in `basisKinds` order -/
  basis : List (List CInfoH)
  /-- `[quotAOf true, quotSoundAOf true]` -/
  quotLifted : List CInfoH
  /-- `divModCertStmts c` for the eight `c` of `natDivModNames`, in that order -/
  certs : List (List (List Handle × Handle))
  deriving Inhabited

/-- **`bi_init`'s model**: names first, then the pinned terms. `none`: the arena is full (NO_CLAIM). -/
def biInitH (st : Store) : Option (WK × Store) := do
  let (wk, st) ← internWk st
  let (nA, st) ← st.mkNAnon
  let (lZ, st) ← st.mkLZero
  let (bs, st) ← encodeBlocks st (basisKinds.map BasisKind.decls)
  let (ql, st) ← encodeCIs st quotLiftedPins
  let (cs, st) ← encodeStmtss st natDivModNames
  pure (⟨wk, nA, lZ, bs, ql, cs⟩, st)

/-! ## Name flags -/

/-- The flag of a well-known name (R0 rows NF_*; 0 = none). -/
def wkFlag (k : WkN) : UInt8 :=
  if k = .eqName then 1
  else if k = .natName then 2
  else if k = .emptyName then 3
  else if k = .falseName then 4
  else if k = .boolName then 5
  else match (WkN.natOpNames ++ WkN.natDivModNames ++ WkN.byteOpNames ++ WkN.ofListGateNames).idxOf? k with
    | some i => (8 + i).toUInt8
    | none => 0

/-- **The flag byte of a name handle**: the flag of the first well-known name whose handle it is. -/
def nameFlag (wk : WK) (h : Handle) : UInt8 :=
  match WkN.all.find? (fun k => wk.names.get k == h) with
  | some k => wkFlag k
  | none => 0

end ConLecheX86.Model.Builtin
