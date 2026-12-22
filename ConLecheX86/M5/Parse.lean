module

public import ConLecheX86.M1.Store
public import ConLecheX86.M4a.Exit
public import ConLecheX86.M4a.Env
public import ConLeche.Frontend.ExportC
public import ConLeche.Verify.Scan.Proof.Line

@[expose] public section

namespace ConLecheX86.Model.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model

/-! ## The line reader -/

/-- A line reader: the syntax record of the line that starts at `i`, and where the next line starts
(`0` when no newline ends the line), or nothing. -/
abbrev LineReader := ByteArray → USize → Option (LineRec × USize)

/-- **What the link needs of a line reader**: what it returns is the line's record by con-leche's
specification (`lineRecord`: the line's bytes are a JSON text whose value the format schema decodes to
`r`) and the position of the next line (`nextLine`). -/
def ReaderSound (rd : LineReader) : Prop :=
  ∀ b i r j, rd b i = some (r, j) → lineRecord (lineRest b i) = some r ∧ j = nextLine b i

/-- con-leche's own scanner as a line reader. -/
def rdScan : LineReader := fun b i =>
  match scanLineFwd b i with
  | .ok r j => some (r, j)
  | .err _ => none

/-! ## The parse state -/

/-- The parse state of one stream: the store, the three id maps (stream index -> handle; index `k` of
`names` is the handle of name id `k`), and the declaration records in the stream's order. -/
structure PState where
  st : Store
  names : Array Handle
  levels : Array Handle
  exprs : Array Handle
  decls : Array (DeclH)

/-- An `Option` of the store (`none` = the store gives up) as an exit. -/
@[inline] def liftO {α : Type} : Option α → Except Exit α
  | some a => .ok a
  | none => .error .exhausted

/-- The handle bound to a stream index (con-leche: "undefined ... index", an internal error). -/
@[inline] def lk (a : Array Handle) (i : Nat) : Except Exit Handle :=
  match a[i]? with
  | some h => .ok h
  | none => .error .exhausted

/-- The id a line binds must be the next one of its kind (front decision S1), and an id map holds fewer
than 2^32 entries. -/
@[inline] def nextId (a : Array Handle) (i : Nat) : Except Exit Unit :=
  if i = a.size ∧ i < 2 ^ 32 then .ok () else .error .decline

/-- **The room test of the declaration area**: whether one more record fits after the records made so
far. A PARAMETER of the parse; the link holds at every room test. -/
abbrev Room := Array DeclH → DeclH → Bool

/-! ## Table entries -/

/-- A name line. -/
def nameEntry (p : PState) (i : Nat) : NameRec → Except Exit PState
  | .str pre s => do
    nextId p.names i
    let hp ← lk p.names pre
    let (hs, st₁) ← liftO (p.st.internS s)
    let (h, st₂) ← liftO (st₁.mkNStr hp hs)
    pure { p with st := st₂, names := p.names.push h }
  | .num pre k => do
    nextId p.names i
    let hp ← lk p.names pre
    let (h, st₁) ← liftO (p.st.mkNNum hp k)
    pure { p with st := st₁, names := p.names.push h }

/-- A level line. -/
def levelEntry (p : PState) (i : Nat) (r : LevelRec) : Except Exit PState := do
  nextId p.levels i
  let (h, st₁) ← match r with
    | .succ u => do liftO (p.st.mkLSucc (← lk p.levels u))
    | .max u v => do liftO (p.st.mkLMax (← lk p.levels u) (← lk p.levels v))
    | .imax u v => do liftO (p.st.mkLIMax (← lk p.levels u) (← lk p.levels v))
    | .param n => do liftO (p.st.mkLParam (← lk p.names n))
  pure { p with st := st₁, levels := p.levels.push h }

/-- The node of an expression line, interned (binder names and infos, `nondep`, dropped). -/
def exprNode (p : PState) : ExprRec → Except Exit (Handle × Store)
  | .bvar k => liftO (p.st.mkBVar k)
  | .sort u => do liftO (p.st.mkSort (← lk p.levels u))
  | .const n us => do
    let hn ← lk p.names n
    let hus ← us.mapM (lk p.levels)
    let (hl, st₁) ← liftO (p.st.internLs hus)
    liftO (st₁.mkConst hn hl)
  | .app f a => do liftO (p.st.mkApp (← lk p.exprs f) (← lk p.exprs a))
  | .lam _ _ ty bd => do liftO (p.st.mkLam (← lk p.exprs ty) (← lk p.exprs bd))
  | .forallE _ _ ty bd => do liftO (p.st.mkForallE (← lk p.exprs ty) (← lk p.exprs bd))
  | .letE _ ty vl bd _ => do
    liftO (p.st.mkLetE (← lk p.exprs ty) (← lk p.exprs vl) (← lk p.exprs bd))
  | .proj tn ix s => do liftO (p.st.mkProj (← lk p.names tn) ix (← lk p.exprs s))
  | .natVal n => liftO (p.st.mkNatLit n)
  | .strVal s => do
    let (hs, st₁) ← liftO (p.st.internS s)
    liftO (st₁.mkStrLit hs)
  | .byteArrayVal b => do
    let (hb, st₁) ← liftO (p.st.internB b)
    liftO (st₁.mkByteLit hb)

/-- An expression line. -/
def exprEntry (p : PState) (i : Nat) (r : ExprRec) : Except Exit PState := do
  nextId p.exprs i
  let (h, st₁) ← exprNode p r
  pure { p with st := st₁, exprs := p.exprs.push h }

/-- `Store.intern`'s miss arm with the store taken apart first: the header and the resolution bit are
read before the call, so the tables are unshared when they are updated. -/
@[noinline] def internAddX (st : Store) (v : Node) (hd : Hdr) (r : Bool) : Handle × Store :=
  match st with
  | ⟨nodes, index, top, cap, res, decl, natRes, strRes⟩ =>
    (top, ⟨nodes.insert top ⟨v, hd⟩, index.insert v top, top + v.words, cap,
      if r then res.insert top else res.erase top, decl, natRes, strRes⟩)

/-- `Store.intern`, in that form. -/
def internX (st : Store) (v : Node) : Option (Handle × Store) :=
  match st.index[v]? with
  | some h => some (h, st)
  | none =>
    if v.fits && decide (st.top + v.words ≤ st.cap) then
      some (internAddX st v (hdrOf st v) (st.resOf v))
    else none

@[csimp] theorem intern_eq_internX : @Store.intern = @internX := by
  funext st v
  cases st
  rfl

/-- `nameEntry`, the state taken apart first. -/
def nameEntryX (p : PState) (i : Nat) (r : NameRec) : Except Exit PState :=
  match p with
  | ⟨st, names, levels, exprs, decls⟩ =>
    match r with
    | .str pre s => do
      nextId names i
      let hp ← lk names pre
      let (hs, st₁) ← liftO (internX st (.s s))
      let (h, st₂) ← liftO (internX st₁ (.n (.str hp hs)))
      pure ⟨st₂, names.push h, levels, exprs, decls⟩
    | .num pre k => do
      nextId names i
      let hp ← lk names pre
      let (h, st₁) ← liftO (internX st (.n (.num hp k)))
      pure ⟨st₁, names.push h, levels, exprs, decls⟩

@[csimp] theorem nameEntry_eq_nameEntryX : @nameEntry = @nameEntryX := by
  funext p i r
  cases p
  cases r <;> rfl

/-- `levelEntry`, the state taken apart first. -/
def levelEntryX (p : PState) (i : Nat) (r : LevelRec) : Except Exit PState :=
  match p with
  | ⟨st, names, levels, exprs, decls⟩ => do
    nextId levels i
    let (h, st₁) ← match r with
      | .succ u => do liftO (internX st (.l (.succ (← lk levels u))))
      | .max u v => do liftO (internX st (.l (.max (← lk levels u) (← lk levels v))))
      | .imax u v => do liftO (internX st (.l (.imax (← lk levels u) (← lk levels v))))
      | .param n => do liftO (internX st (.l (.param (← lk names n))))
    pure ⟨st₁, names, levels.push h, exprs, decls⟩

@[csimp] theorem levelEntry_eq_levelEntryX : @levelEntry = @levelEntryX := by
  funext p i r
  cases p
  rfl

/-- `exprNode` on the store and the maps apart. -/
def exprNodeX (st : Store) (names levels exprs : Array Handle) : ExprRec → Except Exit (Handle × Store)
  | .bvar k => liftO (internX st (.e (.bvar k)))
  | .sort u => do liftO (internX st (.e (.sort (← lk levels u))))
  | .const n us => do
    let hn ← lk names n
    let hus ← us.mapM (lk levels)
    let (hl, st₁) ← liftO (internX st (.ls hus))
    liftO (internX st₁ (.e (.const hn hl)))
  | .app f a => do liftO (internX st (.e (.app (← lk exprs f) (← lk exprs a))))
  | .lam _ _ ty bd => do liftO (internX st (.e (.lam (← lk exprs ty) (← lk exprs bd))))
  | .forallE _ _ ty bd => do liftO (internX st (.e (.forallE (← lk exprs ty) (← lk exprs bd))))
  | .letE _ ty vl bd _ => do
    liftO (internX st (.e (.letE (← lk exprs ty) (← lk exprs vl) (← lk exprs bd))))
  | .proj tn ix s => do liftO (internX st (.e (.proj (← lk names tn) ix (← lk exprs s))))
  | .natVal n => liftO (internX st (.e (.natLit n)))
  | .strVal s => do
    let (hs, st₁) ← liftO (internX st (.s s))
    liftO (internX st₁ (.e (.strLit hs)))
  | .byteArrayVal b => do
    let (hb, st₁) ← liftO (internX st (bytesNode b))
    liftO (internX st₁ (.e (.strLit (hb + byteMark))))

/-- `exprEntry`, the state taken apart first. -/
def exprEntryX (p : PState) (i : Nat) (r : ExprRec) : Except Exit PState :=
  match p with
  | ⟨st, names, levels, exprs, decls⟩ => do
    nextId exprs i
    let (h, st₁) ← exprNodeX st names levels exprs r
    pure ⟨st₁, names, levels, exprs.push h, decls⟩

@[csimp] theorem exprEntry_eq_exprEntryX : @exprEntry = @exprEntryX := by
  funext p i r
  cases p
  cases r <;> rfl

/-! ## Declaration records -/

/-- A declaration's common data over handles (`cvOfF`). -/
def cvH (p : PState) (c : CVRec) : Except Exit (CValH) := do
  pure ⟨← lk p.names c.name, ← c.levelParams.mapM (lk p.names), ← lk p.exprs c.type⟩

/-- `indPiTeleLen` on the store, with an accumulator (the written loop): the number of leading `forallE`
binders, plus `acc`. Gives up on a dangling or not-smaller child (never under `WF`). -/
def piTeleLenH (st : Store) (h : Handle) (acc : Nat) : Except Exit Nat :=
  match st.viewE? h with
  | some (.forallE _ b) => if b < h then piTeleLenH st b (acc + 1) else .error .exhausted
  | some _ => .ok acc
  | none => .error .exhausted
termination_by h

/-- `Expr.piSortTeleLen?` on the store, with an accumulator: `some n` when the term is `n` binders over a
`sort`, `none` when the residual is anything else. -/
def piSortTeleLenH (st : Store) (h : Handle) (acc : Nat) : Except Exit (Option Nat) :=
  match st.viewE? h with
  | some (.forallE _ b) => if b < h then piSortTeleLenH st b (acc + 1) else .error .exhausted
  | some (.sort _) => .ok (some acc)
  | some _ => .ok none
  | none => .error .exhausted
termination_by h

def lastIdx (ns : List Handle) (n : Handle) : Option Nat :=
  (ns.zipIdx.foldl (fun acc x => if x.1 == n then some x.2 else acc) none)

/-- The five feature flags' check (`blockFlagsErr`), as a test. -/
@[inline] def flagsBad (tys : List IndTypeRec) : Bool := (blockFlagsErr tys).isSome

/-- The checks of one recursor record of a non-nested block (`validateIndF`'s last loop). -/
def recCheck (p : PState) (nPd nTypes nCtors : Nat) (tyNames : List Handle) (tyTypes : List Handle)
    (r : IndRecRec) : Except Exit Unit := do
  let rn ← lk p.names r.cv.name
  unless r.numParams == nPd do throw .reject
  unless r.numMotives == nTypes do throw .reject
  unless r.numMinors == nCtors do throw .reject
  match p.st.viewN? rn with
  | some (.str T x) =>
    if p.st.decodeS x == some "rec" then
      for tt in tyNames.zip tyTypes do
        if tt.1 == T then
          match ← piSortTeleLenH p.st tt.2 0 with
          | some n => unless nPd + r.numIndices == n do throw .reject
          | none => pure ()
  | _ => pure ()

/-- **An inductive record, validated**: the block's
constructors in the block's own order, each with its type's name handle, and the declared parameter count;
or an exit. -/
def validateIndH (p : PState) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) :
    Except Exit (List (IndCtorRec × Handle) × Nat) := do
  if tys.any (·.isUnsafe) then throw .decline
  if flagsBad tys then throw .reject
  let nPs := tys.map (·.numParams)
  let nPd := nPs.head?.getD 0
  unless nPs.all (· == nPd) do throw .decline
  let tyNames ← tys.mapM fun t => lk p.names t.cv.name
  for t in tys do
    let an ← t.all.mapM (lk p.names)
    unless an == tyNames do throw .reject
  for r in rcs do
    let an ← r.all.mapM (lk p.names)
    unless an == tyNames do throw .reject
  let tyTypes ← tys.mapM fun t => lk p.exprs t.cv.type
  let listed ← tys.mapM fun t => t.ctors.mapM (lk p.names)
  let ctorNames ← cts.mapM fun c => lk p.names c.cv.name
  let flat := listed.flatten
  unless flat.Nodup do throw .reject
  unless flat.length == cts.length do throw .reject
  let ctsA := cts.toArray
  let mut ordered : Array (IndCtorRec × Handle) := #[]
  for tn in tyNames.zip listed do
    let (T, ns) := tn
    let mut j := 0
    for n in ns do
      let some k := lastIdx ctorNames n | throw .reject
      let some c := ctsA[k]? | throw .reject
      if let some ci := c.cidx then
        unless ci == j do throw .reject
      if let some iw := c.induct then
        let iwn ← lk p.names iw
        unless iwn == T do throw .reject
      let cty ← lk p.exprs c.cv.type
      let len ← piTeleLenH p.st cty 0
      unless nPd + c.numFields == len do throw .reject
      ordered := ordered.push (c, T)
      j := j + 1
  let cts := ordered.toList
  let nested := tys.any (·.numNested != 0)
  for r in (if nested then [] else rcs) do
    recCheck p nPd tys.length cts.length tyNames tyTypes r
  return (cts, nPd)

/-- **An inductive record, assembled** (`indBlockOfF`): one `indDecl`. -/
def indBlockH (p : PState) (tys : List IndTypeRec) (cts : List (IndCtorRec × Handle))
    (rcs : List IndRecRec) (nPd : Nat) : Except Exit (DeclH) := do
  let types ← tys.mapM fun t => do
    pure (CInfoH.indInfo (← cvH p t.cv) { flags := t.flags })
  let ctors ← cts.mapM fun (c, T) => do
    pure (CInfoH.ctorInfo (← cvH p c.cv) c.numParams c.numFields T)
  let recs ← rcs.mapM fun r => do
    let rules ← r.rules.mapM fun ru => do
      pure (RecRuleH.mk (← lk p.names ru.ctor) ru.nfields .plain (← lk p.exprs ru.rhs))
    pure (CInfoH.recInfo (← cvH p r.cv)
      (r.numParams + r.numMotives + r.numMinors + r.numIndices)
      (r.numParams + r.numMotives + r.numMinors) r.k rules)
  return .indDecl (types ++ ctors ++ recs) nPd

/-- The reducibility hint of a `hints` field. -/
def hintOf : HintsRec → ReducibilityHint
  | .«abbrev» => .«abbrev»
  | .«opaque» => .«opaque»
  | .regular n => .regular n

/-- **A declaration line over handles**. -/
def declOfH (p : PState) : DeclRec → Except Exit (DeclH)
  | .ax cvr isUnsafe => do
    let cv ← cvH p cvr
    if isUnsafe then throw .decline
    pure (.axiomDecl cv)
  | .defn cvr value hints safety => do
    let cv ← cvH p cvr
    if safety = "safe" then pure (.defnDecl cv (← lk p.exprs value) (hintOf hints))
    else throw .decline
  | .thm cvr value => do
    let cv ← cvH p cvr
    pure (.thmDecl cv (← lk p.exprs value))
  | .opaq cvr value isUnsafe => do
    let cv ← cvH p cvr
    if isUnsafe then throw .decline
    pure (.opaqueDecl cv (← lk p.exprs value))
  | .quot cvr kind => do
    let cv ← cvH p cvr
    let qk ← match kind with
      | "type" => pure QuotKind.type
      | "ctor" => pure QuotKind.ctor
      | "lift" => pure QuotKind.lift
      | "ind" => pure QuotKind.ind
      | _ => throw .exhausted
    pure (.quotDecl qk cv)
  | .ind tys cts rcs => do
    let (cts', nPd) ← validateIndH p tys cts rcs
    indBlockH p tys cts' rcs nPd

/-! ## One line, the loop, one stream -/

/-- **One line's record applied**: the header only first, every other
record never first. -/
def applyLineM (room : Room) (p : PState) (r : LineRec) (n : Nat) : Except Exit PState :=
  if r.placed (n == 0) then
    match r with
    | .header => .ok p
    | .name i x => nameEntry p i x
    | .level i x => levelEntry p i x
    | .expr i x => exprEntry p i x
    | .decl d => do
      let dh ← declOfH p d
      if room p.decls dh then pure { p with decls := p.decls.push dh } else throw .exhausted
  else .error .exhausted

/-- **Every line from `i` on** (`feedChunk` with `applyFinalLine`, on one whole buffer). -/
def loopM (rd : LineReader) (room : Room) (p : PState) (b : ByteArray) (i : USize) (n : Nat) :
    Except Exit PState :=
  if h : i < b.usize then
    match rd b i with
    | none => .error .exhausted
    | some (r, j) =>
      match applyLineM room p r n with
      | .error e => .error e
      | .ok p' =>
        if j == 0 then .ok p'
        else if hij : i < j then loopM rd room p' b j (n + 1)
        else .error .exhausted
  else .ok p
termination_by b.size - i.toNat
decreasing_by exact Nat.sub_lt_sub_left (usizeInBounds b i h) (USize.lt_iff_toNat_lt.mp hij)

/-- `loopM.induct` is generated here, once, and not in each module that uses it: with `Elab.async = false` two modules
that each generate it cannot be imported together. -/
theorem loopM_induct_generated : True := by
  have := @loopM.induct
  trivial

/-- The start state of a stream's parse on the store `st`: `anonymous` and `zero` interned (found when
the store has them) and bound to index 0 of their maps. -/
def startM (st : Store) : Except Exit PState := do
  let (ha, st₁) ← liftO st.mkNAnon
  let (hz, st₂) ← liftO st₁.mkLZero
  pure ⟨st₂, #[ha], #[hz], #[], #[]⟩

/-- **One stream parsed onto the store `st`**: the store after it and the stream's declaration records,
in the stream's order. -/
def parseStream (rd : LineReader) (room : Room) (st : Store) (b : ByteArray) :
    Except Exit (Store × Array (DeclH)) := do
  if b.size < USize.size then
    let p ← loopM rd room (← startM st) b 0 0
    pure (p.st, p.decls)
  else throw .decline

end ConLecheX86.Model.Parse
