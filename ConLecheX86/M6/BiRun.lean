module

public import ConLecheX86.M6.Builtin
public import ConLecheX86.M6.BiTable

@[expose] public section

namespace ConLecheX86.Model.Builtin

open ConLeche ConLecheX86.Model

/-! ## The step words -/

/-- The number of slots of H (R0 `C_BIH`). -/
def cBIH : Nat := 4096

/-- One step: its op and its three fields. -/
structure BiStep where
  op : Nat
  dst : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **A step word's fields**: op bits 0..7, dst bits 8..23, a bits 24..43, b bits 44..63. -/
def decStep (w : Nat) : BiStep :=
  ⟨w % 2 ^ 8, w / 2 ^ 8 % 2 ^ 16, w / 2 ^ 24 % 2 ^ 20, w / 2 ^ 44 % 2 ^ 20⟩

/-! ## The run state and one step -/

/-- **The run state**: the store, the slots H (`none`: not written), the FLAG list (newest first: the
node's handle and its byte). -/
structure BiSt where
  st : Store
  H : Nat → Option Handle
  flags : List (Handle × Nat)

/-- The empty slots. -/
def emptyH : Nat → Option Handle := fun _ => none

/-- A slot written. -/
def upd {α : Type} (H : Nat → Option α) (i : Nat) (v : α) : Nat → Option α :=
  fun j => if j = i then some v else H j

/-- A slot read through the loop's bound check. -/
def rdS {α : Type} (H : Nat → Option α) (i : Nat) : Option α := if i < cBIH then H i else none

/-- The string of the bytes `[a, a + b)` of the string table (UTF-8; the table's are ASCII). -/
def strOf (strs : List UInt8) (a b : Nat) : Option String :=
  if a + b ≤ strs.length then String.fromUTF8? ⟨((strs.drop a).take b).toArray⟩ else none

/-- The slots `[a, a + b)`, in order. -/
def rdList {α : Type} (H : Nat → Option α) (a b : Nat) : Option (List α) :=
  (List.range b).mapM fun j => rdS H (a + j)

/-- **One step on the store**. -/
def stepH (strs : List UInt8) (r : BiSt) (s : BiStep) : Option BiSt :=
  if cBIH ≤ s.dst then none else
  let put : Option (Handle × Store) → Option BiSt := fun x =>
    x.map fun (h, st) => { r with st := st, H := upd r.H s.dst h }
  let rd := rdS r.H
  match s.op with
  | 1 => do let x ← strOf strs s.a s.b; put (r.st.internS x)
  | 2 => put r.st.mkNAnon
  | 3 => do let p ← rd s.a; let x ← rd s.b; put (r.st.mkNStr p x)
  | 4 => put r.st.mkLZero
  | 5 => do let u ← rd s.a; put (r.st.mkLSucc u)
  | 6 => do let u ← rd s.a; let v ← rd s.b; put (r.st.mkLMax u v)
  | 7 => do let n ← rd s.a; put (r.st.mkLParam n)
  | 8 => do
    let hs ← if s.a + s.b ≤ cBIH then rdList r.H s.a s.b else none
    put (r.st.internLs hs)
  | 9 => do let u ← rd s.a; put (r.st.mkSort u)
  | 10 => do let n ← rd s.a; let us ← rd s.b; put (r.st.mkConst n us)
  | 11 => put (r.st.mkBVar s.a)
  | 12 => do let t ← rd s.b; put (r.st.mkFVar s.a t)
  | 13 => do let f ← rd s.a; let x ← rd s.b; put (r.st.mkApp f x)
  | 14 => do let t ← rd s.a; let x ← rd s.b; put (r.st.mkLam t x)
  | 15 => do let t ← rd s.a; let x ← rd s.b; put (r.st.mkForallE t x)
  | 16 => do let h ← rd s.a; some { r with H := upd r.H s.dst h }
  | 17 => some { r with H := upd r.H s.dst s.a }
  | 18 => do
    let h ← rd s.a
    if s.b ≤ 255 then some { r with flags := (h, s.b) :: r.flags } else none
  | 19 => do let n ← rd s.a; let e ← rd s.b; put (r.st.mkProj n 0 e)
  | 20 => put (r.st.mkNatLit (s.a + s.b))
  | _ => none

/-- **The steps of a word list**, in order. -/
def runSteps (strs : List UInt8) : List Nat → BiSt → Option BiSt
  | [], r => some r
  | w :: ws, r => do runSteps strs ws (← stepH strs r (decStep w))

/-! ## The view of H -/

/-- The slots of a recursor rule at `q`: ctor name, nfields, fire (0 plain, 2 levels), number of levels
(at most 1), the levels, rhs. -/
def ruleH (H : Nat → Option Handle) (q : Nat) : Option RecRuleH := do
  let c ← rdS H q
  let nf ← rdS H (q + 1)
  let fc ← rdS H (q + 2)
  let nl ← rdS H (q + 3)
  let lv ← if nl ≤ 1 then rdList H (q + 4) nl else none
  let rhs ← rdS H (q + 5)
  let fire ← if fc = 0 then some RecRuleFireH.plain else if fc = 2 then some (.levels lv) else none
  pure ⟨c, nf, fire, rhs⟩

/-- **A pin record at slot `b`** (32 slots): 0 kind (1 ind, 2 ctor, 3 rec, 4 axiom), 1 name, 2 type, 3 the
number of level parameters (at most 2), 4.. their names; then the kind's fields. -/
def recH (H : Nat → Option Handle) (b : Nat) : Option CInfoH := do
  let kind ← rdS H b
  let nm ← rdS H (b + 1)
  let ty ← rdS H (b + 2)
  let p ← rdS H (b + 3)
  let lps ← if p ≤ 2 then rdList H (b + 4) p else none
  let cv : CValH := ⟨nm, lps, ty⟩
  if kind = 1 then do
    let np ← rdS H (b + 6)
    let ni ← rdS H (b + 7)
    let eta ← rdS H (b + 8)
    let nz ← rdS H (b + 9)
    let fl ← rdS H (b + 10)
    let na ← rdS H (b + 11)
    let all ← if na ≤ 1 then rdList H (b + 12) na else none
    let nc ← rdS H (b + 13)
    let ctors ← if nc ≤ 1 then rdList H (b + 14) nc else none
    if eta ≤ 1 ∧ nz ≤ 1 ∧ fl = 0 then
      some (.indInfo cv ⟨eta == 1, all, np, ni, ctors, nz == 1, none⟩)
    else none
  else if kind = 2 then do
    let np ← rdS H (b + 6)
    let nf ← rdS H (b + 7)
    let ind ← rdS H (b + 8)
    some (.ctorInfo cv np nf ind)
  else if kind = 3 then do
    let mi ← rdS H (b + 6)
    let rp ← rdS H (b + 7)
    let k ← rdS H (b + 8)
    let nr ← rdS H (b + 9)
    let rules ← if nr ≤ 2 then (List.range nr).mapM (fun j => ruleH H (b + 10 + 8 * j)) else none
    if k ≤ 1 then some (.recInfo cv mi rp (k == 1) rules) else none
  else if kind = 4 then some (.axiomInfo cv)
  else none

/-- **The statements of a certificate at slot `b`**: slot 0 the number (at most 3); statement `s` at
`b + 1 + 5 s`: the number of hypotheses (1 or 2), the hypotheses, the equation (slot 3). -/
def certH (H : Nat → Option Handle) (b : Nat) : Option (List (List Handle × Handle)) := do
  let n ← rdS H b
  if n ≤ 3 then
    (List.range n).mapM fun s => do
      let q := b + 1 + 5 * s
      let nh ← rdS H q
      let h1 ← rdS H (q + 1)
      let hs ← if nh = 1 then some [h1] else if nh = 2 then do pure [h1, ← rdS H (q + 2)] else none
      let e ← rdS H (q + 3)
      pure (hs, e)
  else none

/-- The base slot of pin record `r` and of certificate `c`. -/
def recBase (r : Nat) : Nat := 128 + 32 * r
def certBase (c : Nat) : Nat := 800 + 16 * c

/-- The number of pin records of each basis block, in the order of the records: the five basis blocks
(3, 4, 2, 2, 5); the two lifted quotient forms follow them. -/
def basisSizes : List Nat := [3, 4, 2, 2, 5]

/-- The records `[r, r + n)`. -/
def recsH (H : Nat → Option Handle) (r n : Nat) : Option (List CInfoH) :=
  (List.range n).mapM fun j => recH H (recBase (r + j))

/-- The basis blocks from record `r` on, of the given sizes. -/
def blocksH (H : Nat → Option Handle) : Nat → List Nat → Option (List (List CInfoH))
  | _, [] => some []
  | r, n :: ns => do
    let b ← recsH H r n
    let bs ← blocksH H (r + n) ns
    pure (b :: bs)

/-- The slots `[0, WkN.idxBound)` as an array (`0` at a slot no step wrote): the well-known name `k` is at
`k.idx`. -/
def namesH (H : Nat → Option Handle) : Array Handle :=
  ((List.range WkN.idxBound).map fun i => (H i).getD 0).toArray

/-- **The `WK` view of H**: the well-known name `k` at the slot `k.idx` (each must be written), the anonymous name
at 65, `Level.zero` at 66, the records 0..17, the certificates 0..7. -/
def wkOfH (H : Nat → Option Handle) : Option WK := do
  let _ ← WkN.all.mapM fun k => rdS H k.idx
  let nA ← rdS H 65
  let lZ ← rdS H 66
  let bs ← blocksH H 0 basisSizes
  let ql ← recsH H 16 2
  let cs ← (List.range 8).mapM fun c => certH H (certBase c)
  pure ⟨⟨namesH H⟩, nA, lZ, bs, ql, cs⟩

/-! ## bi_init -/

/-- **The result of `bi_init`**: H, the flags and the `WK` view. -/
structure BiOut where
  H : Nat → Option Handle
  flags : List (Handle × Nat)
  wk : WK

/-- **`bi_init`'s model**: the pinned table run on the store from an empty H. `none`: a maker gave up (the
arena full: NO_CLAIM), or a check of the loop. -/
def biInitT (st : Store) : Option (BiOut × Store) := do
  let r ← runSteps biStrs biSteps ⟨st, emptyH, []⟩
  let wk ← wkOfH r.H
  pure (⟨r.H, r.flags, wk⟩, r.st)

/-- **The flag byte of a name node**: the newest FLAG step's byte on it; 0 if none. -/
def flagT (flags : List (Handle × Nat)) (h : Handle) : Nat :=
  match flags.find? (·.1 == h) with
  | some (_, b) => b
  | none => 0

end ConLecheX86.Model.Builtin
