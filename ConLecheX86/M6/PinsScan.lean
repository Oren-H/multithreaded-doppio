-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.NatOpPinSet
public import ConLecheX86.M1.Opt

@[expose] public section

namespace ConLecheX86.Model.Pins

open ConLeche ConLecheX86.Model

/-! ## The raw share table (what `scanDump` reads) -/

/-- A reference of a share-table entry (con-leche's `PinGen.PinRef`). -/
inductive PRef where
  | idx (i : Nat)
  | anon
  | lzero
  deriving DecidableEq, Repr, Inhabited

/-- One share-table entry (con-leche's `PinGen.PinEntry`, one constructor per tag). -/
inductive PEnt where
  | ns (p : PRef) (s : String)
  | nn (p : PRef) (i : Nat)
  | ls (u : PRef)
  | lM (u v : PRef)
  | lI (u v : PRef)
  | lp (n : PRef)
  | b (i : Nat)
  | f (idx : Nat) (ty : PRef)
  | s (u : PRef)
  | c (n : PRef) (us : List PRef)
  | a (f x : PRef)
  | lam (ty bd : PRef)
  | fa (ty bd : PRef)
  | le (ty v bd : PRef)
  | ln (v : Nat)
  | lstr (s : String)
  | p (sn : PRef) (i : Nat) (e : PRef)
  deriving DecidableEq, Repr, Inhabited

/-- One blob: the root reference and the entries in order. -/
structure PBlob where
  root : PRef
  ents : List PEnt
  deriving DecidableEq, Repr, Inhabited

/-- One operation object of a dump. -/
structure POp where
  op : String
  pin : PBlob
  proofs : List PBlob
  typePins : List (String × PBlob)
  deriving Repr, Inhabited

/-- One dump, as read. -/
structure PDump where
  toolchain : String
  ops : List POp
  deriving Repr, Inhabited

/-! ## The scanner (bytes to a raw dump; pure) -/

/-- The bytes of an ASCII literal. -/
def lit (s : String) : List UInt8 := s.toUTF8.toList

/-- Strip a literal prefix. -/
def strip : List UInt8 → List UInt8 → Option (List UInt8)
  | [], xs => some xs
  | p :: ps, x :: xs => if p == x then strip ps xs else none
  | _ :: _, [] => none

/-- A decimal digit. -/
@[inline] def isDigit (x : UInt8) : Bool := 48 ≤ x && x ≤ 57

/-- The digits at the front, as a number, and the rest (accumulator form). -/
def digits (acc : Nat) : List UInt8 → Nat × List UInt8
  | x :: xs => if isDigit x then digits (acc * 10 + (x.toNat - 48)) xs else (acc, x :: xs)
  | [] => (acc, [])

/-- `NAT := -0 | 0 | [1-9][0-9]*` (the scanner's `ps_nat` forms; `-0` is the number 0, as Lean's JSON reads
it; no bound here: the written code's 19-digit bound only gives up more often). -/
def rdNat : List UInt8 → Option (Nat × List UInt8)
  | x :: xs =>
    if x == 45 then
      match xs with
      | y :: ys => if y == 48 then some (0, ys) else none
      | [] => none
    else if x == 48 then some (0, xs)
    else if isDigit x then some (digits (x.toNat - 48) xs)
    else none
  | [] => none

/-- A string byte (`ps_str` without its escape path): at least `0x20`, other than `"` and `\`. -/
@[inline] def strByte (x : UInt8) : Bool := 32 ≤ x && x != 34 && x != 92

/-- The body of a string up to its closing quote (bytes accumulated in reverse); the bytes must be valid
UTF-8 (`String.fromUTF8?`), and the value is the string they encode. -/
def strBody (acc : List UInt8) : List UInt8 → Option (String × List UInt8)
  | x :: xs =>
    if x == 34 then (String.fromUTF8? ⟨acc.reverse.toArray⟩).map fun s => (s, xs)
    else if strByte x then strBody (x :: acc) xs
    else none
  | [] => none

def rdStr : List UInt8 → Option (String × List UInt8)
  | x :: xs => if x == 34 then strBody [] xs else none
  | [] => none

def rdRef (xs : List UInt8) : Option (PRef × List UInt8) :=
  match strip (lit "\"anon\"") xs with
  | some r => some (.anon, r)
  | none =>
    match strip (lit "\"lzero\"") xs with
    | some r => some (.lzero, r)
    | none => (rdNat xs).map fun (n, r) => (.idx n, r)

/-- `,REF` repeated, then `]` (the tail of a nonempty reference list; fuel: each round consumes at least
one byte). -/
def rdRefsTailF : Nat → List UInt8 → Option (List PRef × List UInt8)
  | 0, _ => none
  | n + 1, y :: ys =>
    if y == 93 then some ([], ys)
    else if y == 44 then
      match rdRef ys with
      | some (r, zs) => (rdRefsTailF n zs).map fun (rs, ws) => (r :: rs, ws)
      | none => none
    else none
  | _ + 1, [] => none

/-- `[` (REF (`,` REF)*)? `]`. -/
def rdRefs (xs : List UInt8) : Option (List PRef × List UInt8) := do
  let xs ← strip (lit "[") xs
  match strip (lit "]") xs with
  | some r => some ([], r)
  | none =>
    let (r, ys) ← rdRef xs
    let (rs, zs) ← rdRefsTailF (ys.length + 1) ys
    pure (r :: rs, zs)

/-- `,` then a reference. -/
@[inline] def cRef (xs : List UInt8) : Option (PRef × List UInt8) := do
  rdRef (← strip (lit ",") xs)

/-- `,` then a number. -/
@[inline] def cNat (xs : List UInt8) : Option (Nat × List UInt8) := do
  rdNat (← strip (lit ",") xs)

/-- `,` then a string. -/
@[inline] def cStr (xs : List UInt8) : Option (String × List UInt8) := do
  rdStr (← strip (lit ",") xs)

/-- The arguments of an entry by its tag, then `]`. -/
def rdArgs (tag : String) (xs : List UInt8) : Option (PEnt × List UInt8) := do
  let close := fun (e : PEnt) (ys : List UInt8) => (strip (lit "]") ys).map fun zs => (e, zs)
  if tag = "ns" then do
    let (p, xs) ← cRef xs; let (s, xs) ← cStr xs; close (.ns p s) xs
  else if tag = "nn" then do
    let (p, xs) ← cRef xs; let (i, xs) ← cNat xs; close (.nn p i) xs
  else if tag = "ls" then do
    let (u, xs) ← cRef xs; close (.ls u) xs
  else if tag = "lM" then do
    let (u, xs) ← cRef xs; let (v, xs) ← cRef xs; close (.lM u v) xs
  else if tag = "lI" then do
    let (u, xs) ← cRef xs; let (v, xs) ← cRef xs; close (.lI u v) xs
  else if tag = "lp" then do
    let (n, xs) ← cRef xs; close (.lp n) xs
  else if tag = "b" then do
    let (i, xs) ← cNat xs; close (.b i) xs
  else if tag = "f" then do
    let (i, xs) ← cNat xs; let (t, xs) ← cRef xs; close (.f i t) xs
  else if tag = "s" then do
    let (u, xs) ← cRef xs; close (.s u) xs
  else if tag = "c" then do
    let (n, xs) ← cRef xs; let (us, xs) ← rdRefs (← strip (lit ",") xs); close (.c n us) xs
  else if tag = "a" then do
    let (f, xs) ← cRef xs; let (x, xs) ← cRef xs; close (.a f x) xs
  else if tag = "lam" then do
    let (t, xs) ← cRef xs; let (b, xs) ← cRef xs; close (.lam t b) xs
  else if tag = "fa" then do
    let (t, xs) ← cRef xs; let (b, xs) ← cRef xs; close (.fa t b) xs
  else if tag = "le" then do
    let (t, xs) ← cRef xs; let (v, xs) ← cRef xs; let (b, xs) ← cRef xs; close (.le t v b) xs
  else if tag = "ln" then do
    let (v, xs) ← cNat xs; close (.ln v) xs
  else if tag = "lstr" then do
    let (s, xs) ← cStr xs; close (.lstr s) xs
  else if tag = "p" then do
    let (s, xs) ← cRef xs; let (i, xs) ← cNat xs; let (e, xs) ← cRef xs; close (.p s i e) xs
  else none

/-- One entry line: `[` STR args `]`, then the end of the line or `,` and the end of the line.
The boolean says whether the comma was there (more entries follow). -/
def rdEntryLine (xs : List UInt8) : Option (PEnt × Bool) := do
  let xs ← strip (lit "[") xs
  let (tag, xs) ← rdStr xs
  let (e, xs) ← rdArgs tag xs
  match xs with
  | [] => some (e, false)
  | [44] => some (e, true)
  | _ => none

/-- The lines of a slice: split at `\n`; the slice must end with `\n`. -/
def splitLines (bs : List UInt8) : Option (List (List UInt8)) :=
  go [] [] bs
where
  /-- `cur`: the current line reversed; `acc`: the finished lines reversed. -/
  go (acc : List (List UInt8)) (cur : List UInt8) : List UInt8 → Option (List (List UInt8))
    | [] => if cur.isEmpty then some acc.reverse else none
    | x :: xs => if x == 10 then go (cur.reverse :: acc) [] xs else go acc (x :: cur) xs

/-- Lines remaining after a parse step. -/
abbrev Lines := List (List UInt8)

/-- The entry lines of a blob, after its header line, up to and including `]}`. -/
def rdEntries : Lines → Option (List PEnt × Lines)
  | [] => none
  | l :: ls =>
    if l == lit "]}" then some ([], ls)
    else match rdEntryLine l with
      | some (e, true) => (rdEntries ls).map fun (es, r) => (e :: es, r)
      | some (e, false) =>
        match ls with
        | l' :: ls' => if l' == lit "]}" then some ([e], ls') else none
        | [] => none
      | none => none

/-- `{"root":REF,"entries":[` and the entries. -/
def rdBlob : Lines → Option (PBlob × Lines)
  | [] => none
  | l :: ls => do
    let xs ← strip (lit "\x7b\"root\":") l
    let (r, xs) ← rdRef xs
    let xs ← strip (lit ",\"entries\":[") xs
    if xs.isEmpty then
      let (es, ls) ← rdEntries ls
      pure (⟨r, es⟩, ls)
    else none

/-- A whole line of the form `<pre>STR<post>`. -/
def rdStrLine (pre post : String) (l : List UInt8) : Option String := do
  let xs ← strip (lit pre) l
  let (s, xs) ← rdStr xs
  if xs == lit post then some s else none

/-- The proof blobs: BLOB (`,` BLOB)* then `],"typePins":[` (fuel: lines). -/
def rdProofs : Nat → Lines → Option (List PBlob × Lines)
  | 0, _ => none
  | n + 1, ls => do
    let (b, ls) ← rdBlob ls
    match ls with
    | l :: ls' =>
      if l == lit "," then (rdProofs n ls').map fun (bs, r) => (b :: bs, r)
      else if l == lit "],\"typePins\":[" then some ([b], ls')
      else none
    | [] => none

/-- The type pins: TP (`},` TP)* `}` then `]` (fuel: lines). -/
def rdTypePins : Nat → Lines → Option (List (String × PBlob) × Lines)
  | 0, _ => none
  | n + 1, l :: ls => do
    let s ← rdStrLine "\x7b\"name\":" ",\"type\":" l
    let (b, ls) ← rdBlob ls
    match ls with
    | l' :: ls' =>
      if l' == lit "}," then (rdTypePins n ls').map fun (ps, r) => ((s, b) :: ps, r)
      else if l' == lit "}" then
        match ls' with
        | l'' :: ls'' => if l'' == lit "]" then some ([(s, b)], ls'') else none
        | [] => none
      else none
    | [] => none
  | _ + 1, [] => none

/-- One operation object, from its `{` line through its `]` line (the `},` / `}` after it is the caller's). -/
def rdOp (fuel : Nat) : Lines → Option (POp × Lines)
  | l0 :: l1 :: l2 :: l3 :: l4 :: ls => do
    if l0 != lit "\x7b" then none
    let op ← rdStrLine "\"op\":" "," l1
    let _ ← rdStrLine "\"pinName\":" "," l2
    let _ ← rdStrLine "\"proofsName\":" "," l3
    if l4 != lit "\"pin\":" then none
    let (pin, ls) ← rdBlob ls
    let (proofs, ls) ← match ls with
      | l :: ls' =>
        if l == lit ",\"proofs\":[" then
          match ls' with
          | l' :: ls'' => if l' == lit "],\"typePins\":[" then some ([], ls'') else rdProofs fuel ls'
          | [] => none
        else none
      | [] => none
    let (tps, ls) ← match ls with
      | l :: ls' => if l == lit "]" then some ([], ls') else rdTypePins fuel ls
      | [] => none
    pure (⟨op, pin, proofs, tps⟩, ls)
  | _ => none

/-- The operations: OP (`},` OP)* `}` then `]`, `}` and the end of the slice (fuel: lines). -/
def rdOps : Nat → Lines → Option (List POp)
  | 0, _ => none
  | n + 1, ls => do
    let (o, ls) ← rdOp (n + 1) ls
    match ls with
    | l :: ls' =>
      if l == lit "}," then (rdOps n ls').map (o :: ·)
      else if l == lit "}" then
        if ls' == [lit "]", lit "}"] then some [o] else none
      else none
    | [] => none

def rdHeader (tc : Option String) : Lines → Option (Option String × Lines)
  | [] => none
  | l :: ls =>
    if l == lit "\"ops\":[" then some (tc, ls)
    else
      match tc with
      | some _ => rdHeader tc ls
      | none => rdHeader (rdStrLine "\"toolchain\":" "," l) ls

/-- **One dump slice, scanned**: bytes `[lo, lo + len)` of the buffer. Pure; `none` = malformed. -/
def scanDump (buf : ByteArray) (lo len : Nat) : Option PDump := do
  let ls ← splitLines (buf.extract lo (lo + len)).toList
  match ls with
  | l0 :: l1 :: ls =>
    if l0 != lit "\x7b" then none
    if l1 != lit "\"format\":\"con-leche-natop-pins/4\"," then none
    let (tc, ls) ← rdHeader none ls
    let tc ← tc
    let ops ← rdOps (ls.length + 1) ls
    pure ⟨tc, ops⟩
  | _ => none

/-! ## The variant slices of the buffer -/

/-- The 8-byte little-endian word at `o` (bytes past the end read as 0; only called when it fits). -/
def u64le (buf : ByteArray) (o : Nat) : Nat :=
  (List.range 8).foldr (fun i acc => acc * 256 + (buf.get! (o + i)).toNat) 0

/-- **The slice at offset `o`**: its length `L` when the 8-byte LE length word at `o` and the `L` bytes
after it fit in the buffer (the bytes are `[o + 8, o + 8 + L)`); `none` ends the list of variants. -/
def sliceAt (buf : ByteArray) (o : Nat) : Option Nat :=
  if o + 8 ≤ buf.size then
    if o + 8 + u64le buf o ≤ buf.size then some (u64le buf o) else none
  else none

theorem sliceAt_le {buf : ByteArray} {o L : Nat} (h : sliceAt buf o = some L) : o + 8 + L ≤ buf.size := by
  unfold sliceAt at h
  by_cases h1 : o + 8 ≤ buf.size <;> by_cases h2 : o + 8 + u64le buf o ≤ buf.size <;> simp_all

/-! ## Values: con-leche's (the ghost side) and handles (the model side) -/

/-- The field order of `NatOpPinSet` (con-leche's `pinSetOpOrder`): eleven operations. -/
def opOrder : List String :=
  ["Nat.div", "Nat.mod", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
   "String", "String.ofList", "Char.ofNat"]

/-- The operation object of a name (the first one, as con-leche's loader takes it). -/
def findOp (d : PDump) (name : String) : Option POp := d.ops.find? (·.op == name)

/-- A type pin's name: the string split at `.`, each component nonempty (`"Decidable.rec"` is
`.str (.str .anonymous "Decidable") "rec"`, as con-leche's loader makes it). -/
def nameOfStr (s : String) : Option Name :=
  let cs := s.splitOn "."
  if cs.all (fun c => !c.isEmpty) then some (cs.foldl Name.str .anonymous) else none

/-- **A pin set from its fields** (shared by both sides): 11 pins, 11 proof lists, 11 type-pin lists in
`opOrder`. The last pin is dropped: `NatOpPinSet` has no pin field for `Char.ofNat` (con-leche's `pinlessOps`). -/
def mkSet (tc : String) (pins : List Expr) (proofs : List (List Expr)) (tps : List (List (Name × Expr))) :
    Option NatOpPinSet :=
  match pins, proofs, tps with
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, _], [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10],
      [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10] =>
    some ⟨tc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10,
      t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩
  | _, _, _ => none

/-! ### The ghost side: con-leche values -/

/-- A value of a share-table entry. -/
inductive PVal where
  | n (x : Name)
  | l (x : Level)
  | e (x : Expr)
  deriving Inhabited

/-- A name reference (`anon` or an earlier name entry). -/
def getN (tab : Array PVal) : PRef → Option Name
  | .anon => some .anonymous
  | .idx i => match tab[i]? with | some (.n x) => some x | _ => none
  | .lzero => none

/-- A level reference (`lzero` or an earlier level entry). -/
def getL (tab : Array PVal) : PRef → Option Level
  | .lzero => some .zero
  | .idx i => match tab[i]? with | some (.l x) => some x | _ => none
  | .anon => none

/-- An expression reference (an earlier expression entry). -/
def getE (tab : Array PVal) : PRef → Option Expr
  | .idx i => match tab[i]? with | some (.e x) => some x | _ => none
  | _ => none

/-- The value of one entry (con-leche's `PinEntry.value`) over the earlier entries' values. -/
def entE (tab : Array PVal) : PEnt → Option PVal
  | .ns p s => (getN tab p).map fun x => .n (.str x s)
  | .nn p i => (getN tab p).map fun x => .n (.num x i)
  | .ls u => (getL tab u).map fun x => .l (.succ x)
  | .lM u v => opt2 (fun x y => .l (.max x y)) (getL tab u) (getL tab v)
  | .lI u v => opt2 (fun x y => .l (.imax x y)) (getL tab u) (getL tab v)
  | .lp n => (getN tab n).map fun x => .l (.param x)
  | .b i => some (.e (.bvar i))
  | .f i ty => (getE tab ty).map fun x => .e (.fvar i x)
  | .s u => (getL tab u).map fun x => .e (.sort x)
  | .c n us => opt2 (fun x ys => .e (.const x ys)) (getN tab n) (us.mapM (getL tab))
  | .a f x => opt2 (fun y z => .e (.app y z)) (getE tab f) (getE tab x)
  | .lam ty b => opt2 (fun y z => .e (.lam y z)) (getE tab ty) (getE tab b)
  | .fa ty b => opt2 (fun y z => .e (.forallE y z)) (getE tab ty) (getE tab b)
  | .le ty v b => opt3 (fun y z w => .e (.letE y z w)) (getE tab ty) (getE tab v) (getE tab b)
  | .ln v => some (.e (.lit (.natVal v)))
  | .lstr s => some (.e (.lit (.strVal s)))
  | .p sn i e => opt2 (fun x y => .e (.proj x i y)) (getN tab sn) (getE tab e)

/-- The table of a blob's values, entry by entry. -/
def tabE (tab : Array PVal) : List PEnt → Option (Array PVal)
  | [] => some tab
  | en :: es => do tabE (tab.push (← entE tab en)) es

/-- **A blob's value** (ghost): its root's. -/
def blobE (bl : PBlob) : Option Expr := do getE (← tabE #[] bl.ents) bl.root

/-- **One variant as con-leche's value** (ghost). -/
def setE (d : PDump) : Option NatOpPinSet := do
  let ops ← opOrder.mapM (findOp d)
  let pins ← ops.mapM (fun o => blobE o.pin)
  let proofs ← ops.mapM (fun o => o.proofs.mapM blobE)
  let tps ← ops.mapM (fun o => o.typePins.mapM fun (s, bl) => opt2 Prod.mk (nameOfStr s) (blobE bl))
  mkSet d.toolchain pins proofs tps

/-- A variant slice (bytes `[lo, lo + len)`) as con-leche's value (ghost). -/
def variantE (buf : ByteArray) (lo len : Nat) : Option NatOpPinSet := do
  setE (← scanDump buf lo len)

/-- The variants from offset `o` on, up to the first slice that does not fit or does not scan and build
(ghost). -/
def pinsFrom (buf : ByteArray) (o : Nat) : List NatOpPinSet :=
  match h : sliceAt buf o with
  | none => []
  | some L =>
    match variantE buf (o + 8) L with
    | some x => x :: pinsFrom buf (o + 8 + L)
    | none => []
termination_by buf.size - o
decreasing_by have := sliceAt_le h; omega

/-- **THE PIN VIEW** (ghost): the pin list a pin buffer denotes. -/
def pinsOfBuf (buf : ByteArray) : List NatOpPinSet := pinsFrom buf 0

end ConLecheX86.Model.Pins
