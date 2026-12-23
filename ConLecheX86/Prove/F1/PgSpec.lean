-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F1.PgView
import ConLecheX86.Prove.F1.IndLRec
import ConLecheX86.Prove.F1.ObjFresh
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.LineSchema
import ConLeche.Verify.Scan.Spec.Line
import ConLeche.Verify.Scan.Proof.JsonParse

open Kraken.X64

open ConLeche ConLeche.Frontend
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

namespace ConLecheX86.Prove.F1.PgLine

open ConLecheX86.Prove.F1.PgView

/-! ## Words of LREC -/

/-- Word `i` of a word list (0 past its end). -/
abbrev wd (lr : List (BitVec 64)) (i : Nat) : BitVec 64 := lr.getD i 0#64

/-- Word `i`, as a natural number. -/
abbrev wn (lr : List (BitVec 64)) (i : Nat) : Nat := (wd lr i).toNat

/-! ## JSON continuations -/

def LCont (L : List (BitVec 8)) (kvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseMembers (line (L.drop c)) = some (ws, rest) →
    parseValue (skipWs (line L)) = some (.obj (kvs ++ ws), rest)

def LContA (L : List (BitVec 8)) (kvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseAfterMember (line (L.drop c)) = some (ws, rest) →
    parseValue (skipWs (line L)) = some (.obj (kvs ++ ws), rest)

def LMem (L : List (BitVec 8)) (kvs : List (String × Json)) (k : String) (cv : Nat) : Prop :=
  ∀ v ce, cv ≤ ce → ce ≤ L.length → 0x0A#8 ∉ L.take ce →
    parseValue (line (L.drop cv)) = some (v, line (L.drop ce)) → LContA L (kvs ++ [(k, v)]) ce

def OCont (L : List (BitVec 8)) (c1 : Nat) (okvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseMembers (line (L.drop c)) = some (ws, rest) →
    parseValue (line (L.drop c1)) = some (.obj (okvs ++ ws), rest)

def OContA (L : List (BitVec 8)) (c1 : Nat) (okvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseAfterMember (line (L.drop c)) = some (ws, rest) →
    parseValue (line (L.drop c1)) = some (.obj (okvs ++ ws), rest)

/-- **An object member whose value starts at `cv`.** -/
def OMem (L : List (BitVec 8)) (c1 : Nat) (okvs : List (String × Json)) (k : String) (cv : Nat) : Prop :=
  ∀ v ce, cv ≤ ce → ce ≤ L.length → 0x0A#8 ∉ L.take ce →
    parseValue (line (L.drop cv)) = some (v, line (L.drop ce)) → OContA L c1 (okvs ++ [(k, v)]) ce

/-! ## Strings and NAT lists the words point to -/

/-- **The UTF-8 bytes of `s` are at `ptr`**: in the line (at `base + o`), or at STRBUF's base (`ps_str`'s two
places, `PsStr.StrWhere`). -/
def StrAt (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (ptr : BitVec 64) (s : String) : Prop :=
  (∃ o, ptr = base + BitVec.ofNat 64 o ∧ o + s.utf8ByteSize ≤ L.length ∧
      bytesU ((L.drop o).take s.utf8ByteSize) = s.toUTF8.toList) ∨
    (ptr = wi.sbase ∧ bytesU (wi.sbuf.take s.utf8ByteSize) = s.toUTF8.toList)

/-- **The bytes of `b` are at `ptr`**: at STRBUF's base, where `ps_hex` writes the bytes a hexadecimal literal
denotes. -/
def BytesAt (wi : LImg) (ptr : BitVec 64) (b : ByteArray) : Prop :=
  ptr = wi.sbase ∧ bytesU (wi.sbuf.take b.size) = b.data.toList

/-- **The NATs `xs` are in LISTBUF at `ptr`**, below its top, `cnt` of them. -/
def NatsAt (wi : LImg) (ptr : BitVec 64) (cnt : Nat) (xs : List Nat) : Prop :=
  cnt = xs.length ∧ (∀ v ∈ xs, v < 2 ^ 64) ∧
    ∃ o, ptr = wi.c.LA.b + BitVec.ofNat 64 (8 * o) ∧ o + xs.length ≤ wi.c.LA.n ∧
      (wi.c.LA.W.drop o).take xs.length = xs.map (BitVec.ofNat 64)

/-! ## Codes -/

/-- `binderInfo`'s code (the row of `pg_line__binfo`). -/
def biCode : BinderInfoRec → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-- `hints`' code (the rows of `pg_line__hstr`; 2 for `{"regular": n}`). -/
def hCode : HintsRec → Nat
  | .opaque => 0
  | .abbrev => 1
  | .regular _ => 2

/-- `hints`' height (0 but for `regular`). -/
def hHeight : HintsRec → Nat
  | .regular n => n
  | _ => 0

/-- The index key's code (r12d's bits 0-1: scanLineLoop's idxKind). -/
def idxCode : Option (IdxKey × Nat) → Nat
  | none => 0
  | some (.in, _) => 1
  | some (.il, _) => 2
  | some (.ie, _) => 3

/-- The index's value (LREC word 1). -/
def idxVal : Option (IdxKey × Nat) → Nat
  | none => 0
  | some (_, n) => n

/-! ## LREC stands for a payload -/

/-- The common data of a declaration in words 2 (name), 3-4 (levelParams: pointer, count), 5 (type). -/
def CVAt (wi : LImg) (lr : List (BitVec 64)) (cv : CVRec) : Prop :=
  wn lr 2 = cv.name ∧ NatsAt wi (wd lr 3) (wn lr 4) cv.levelParams ∧ wn lr 5 = cv.type

def IndAt (wi : LImg) (lr : List (BitVec 64)) (ts : List IndTypeRec) (cs : List IndCtorRec)
    (rs : List IndRecRec) : Prop :=
  lr.length = 12 ∧ Obj.IndLRec ((lr.set 1 0#64).take 8) wi.c (.ind ts cs rs) ∧
    Obj.IndApartAt ((lr.set 1 0#64).take 8) wi.c (.ind ts cs rs)

/-- **LREC's 12 words stand for the payload `pl`**. -/
def PlAt (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (lr : List (BitVec 64)) : LinePayload → Prop
  | .absent => wn lr 0 = 0 ∧ ∀ j, 2 ≤ j → j < 12 → wd lr j = 0#64
  | .header => wn lr 0 = 23
  | .name (.str q s) => wn lr 0 = 1 ∧ wn lr 2 = q ∧ wn lr 4 = s.utf8ByteSize ∧ StrAt base L wi (wd lr 3) s
  | .name (.num q k) => wn lr 0 = 2 ∧ wn lr 2 = q ∧ wn lr 3 = k
  | .level (.succ u) => wn lr 0 = 3 ∧ wn lr 2 = u
  | .level (.max a b) => wn lr 0 = 4 ∧ wn lr 2 = a ∧ wn lr 3 = b
  | .level (.imax a b) => wn lr 0 = 5 ∧ wn lr 2 = a ∧ wn lr 3 = b
  | .level (.param n) => wn lr 0 = 6 ∧ wn lr 2 = n
  | .expr (.bvar k) => wn lr 0 = 7 ∧ wn lr 2 = k
  | .expr (.sort u) => wn lr 0 = 8 ∧ wn lr 2 = u
  | .expr (.const n us) => wn lr 0 = 9 ∧ wn lr 2 = n ∧ NatsAt wi (wd lr 3) (wn lr 4) us
  | .expr (.app f a) => wn lr 0 = 10 ∧ wn lr 2 = f ∧ wn lr 3 = a
  | .expr (.lam n bi t b) => wn lr 0 = 11 ∧ wn lr 2 = n ∧ wn lr 3 = biCode bi ∧ wn lr 4 = t ∧ wn lr 5 = b
  | .expr (.forallE n bi t b) => wn lr 0 = 12 ∧ wn lr 2 = n ∧ wn lr 3 = biCode bi ∧ wn lr 4 = t ∧ wn lr 5 = b
  | .expr (.letE n t v b nd) =>
      wn lr 0 = 13 ∧ wn lr 2 = n ∧ wn lr 3 = t ∧ wn lr 4 = v ∧ wn lr 5 = b ∧ wn lr 6 = nd.toNat
  | .expr (.proj tn i s) => wn lr 0 = 14 ∧ wn lr 2 = tn ∧ wn lr 3 = i ∧ wn lr 4 = s
  | .expr (.natVal n) => wn lr 0 = 15 ∧
      ∃ s, decimalValue? s = some n ∧ wn lr 3 = s.utf8ByteSize ∧ StrAt base L wi (wd lr 2) s
  | .expr (.strVal s) => wn lr 0 = 16 ∧ wn lr 3 = s.utf8ByteSize ∧ StrAt base L wi (wd lr 2) s
  | .expr (.byteArrayVal b) => wn lr 0 = 24 ∧ wn lr 3 = b.size ∧ BytesAt wi (wd lr 2) b
  | .decl (.ax cv u) => wn lr 0 = 17 ∧ CVAt wi lr cv ∧ wn lr 6 = u.toNat
  | .decl (.defn cv v h s) => wn lr 0 = 18 ∧ CVAt wi lr cv ∧ wn lr 6 = v ∧ wn lr 7 = hCode h ∧
      wn lr 8 = hHeight h ∧ wn lr 10 = s.utf8ByteSize ∧ StrAt base L wi (wd lr 9) s
  | .decl (.thm cv v) => wn lr 0 = 19 ∧ CVAt wi lr cv ∧ wn lr 6 = v
  | .decl (.opaq cv v u) => wn lr 0 = 20 ∧ CVAt wi lr cv ∧ wn lr 6 = v ∧ wn lr 7 = u.toNat
  | .decl (.quot cv k) => wn lr 0 = 21 ∧ CVAt wi lr cv ∧ wn lr 7 = k.utf8ByteSize ∧ StrAt base L wi (wd lr 6) k
  | .decl (.ind ts cs rs) => wn lr 0 = 22 ∧ IndAt wi lr ts cs rs

/-! ## The payload objects -/

/-- The value of one descriptor row in an object's state. -/
inductive RV where
  | nat (n : Nat)
  | bool (b : Bool)
  | nats (xs : List Nat)
  | str (s : String)
  | binfo (b : BinderInfoRec)
  | hints (h : HintsRec)
  | none

/-- **An object kind of the payload**: con-leche's `decodeObject` arguments (state, field table, required mask,
initial state), the payload built from the final state, and the value of each descriptor row. -/
structure OKind where
  σ : Type
  fields : Key → Option (Field σ)
  req : UInt32
  init : σ
  pay : σ → LinePayload
  get : σ → Nat → RV

def strK : OKind := ⟨Nat × String, strNameFields, 3, (0, ""), fun (q, s) => .name (.str q s),
  fun (q, s) j => if j = 0 then .nat q else .str s⟩
def numK : OKind := ⟨Nat × Nat, numNameFields, 3, (0, 0), fun (n, q) => .name (.num q n),
  fun (n, q) j => if j = 0 then .nat n else .nat q⟩
def appK : OKind := ⟨Nat × Nat, appFields, 3, (0, 0), fun (a, f) => .expr (.app f a),
  fun (a, f) j => if j = 0 then .nat a else .nat f⟩
def binderGet : BinderInfoRec × Nat × Nat × Nat → Nat → RV := fun (bi, b, n, t) j =>
  if j = 0 then .binfo bi else if j = 1 then .nat b else if j = 2 then .nat n else .nat t
def lamK : OKind := ⟨BinderInfoRec × Nat × Nat × Nat, binderFields, 15, (.default, 0, 0, 0),
  fun (bi, b, n, t) => .expr (.lam n bi t b), binderGet⟩
def forallK : OKind := ⟨BinderInfoRec × Nat × Nat × Nat, binderFields, 15, (.default, 0, 0, 0),
  fun (bi, b, n, t) => .expr (.forallE n bi t b), binderGet⟩
def letK : OKind := ⟨Nat × Nat × Bool × Nat × Nat, letFields, 27, (0, 0, false, 0, 0),
  fun (b, n, d, t, v) => .expr (.letE n t v b d),
  fun (b, n, d, t, v) j =>
    if j = 0 then .nat b else if j = 1 then .nat n else if j = 2 then .bool d else if j = 3 then .nat t
    else .nat v⟩
def constK : OKind := ⟨Nat × List Nat, constFields, 3, (0, []), fun (n, us) => .expr (.const n us),
  fun (n, us) j => if j = 0 then .nat n else .nats us⟩
def projK : OKind := ⟨Nat × Nat × Nat, projFields, 7, (0, 0, 0), fun (i, s, t) => .expr (.proj t i s),
  fun (i, s, t) j => if j = 0 then .nat i else if j = 1 then .nat s else .nat t⟩
def axiomK : OKind := ⟨DeclFields, axiomFields, 15, {}, fun d => .decl (.ax d.cv d.isUnsafe),
  fun d j => if j = 0 then .bool d.isUnsafe else if j = 1 then .nats d.cv.levelParams
    else if j = 2 then .nat d.cv.name else .nat d.cv.type⟩
def defK : OKind := ⟨DeclFields, defFields, 124, {}, fun d => .decl (.defn d.cv d.value d.hints d.safety),
  fun d j => if j = 0 then .none else if j = 1 then .hints d.hints else if j = 2 then .nats d.cv.levelParams
    else if j = 3 then .nat d.cv.name else if j = 4 then .str d.safety else if j = 5 then .nat d.cv.type
    else .nat d.value⟩
def thmK : OKind := ⟨DeclFields, thmFields, 30, {}, fun d => .decl (.thm d.cv d.value),
  fun d j => if j = 0 then .none else if j = 1 then .nats d.cv.levelParams else if j = 2 then .nat d.cv.name
    else if j = 3 then .nat d.cv.type else .nat d.value⟩
def opaqueK : OKind := ⟨DeclFields, opaqueFields, 62, {}, fun d => .decl (.opaq d.cv d.value d.isUnsafe),
  fun d j => if j = 0 then .none else if j = 1 then .bool d.isUnsafe else if j = 2 then .nats d.cv.levelParams
    else if j = 3 then .nat d.cv.name else if j = 4 then .nat d.cv.type else .nat d.value⟩
def quotK : OKind := ⟨DeclFields, quotFields, 15, {}, fun d => .decl (.quot d.cv d.kind),
  fun d j => if j = 0 then .str d.kind else if j = 1 then .nats d.cv.levelParams else if j = 2 then .nat d.cv.name
    else .nat d.cv.type⟩

/-- **The object kind of LREC kind `k`** (`LK_*`: 1 str, 2 num, 9 const, 10 app, 11 lam, 12 forallE, 13 letE,
14 proj, 17 axiom, 18 def, 19 thm, 20 opaque, 21 quot; any other: `strK`, never used). -/
def okind (k : Nat) : OKind :=
  if k = 2 then numK else if k = 9 then constK else if k = 10 then appK else if k = 11 then lamK
  else if k = 12 then forallK else if k = 13 then letK else if k = 14 then projK else if k = 17 then axiomK
  else if k = 18 then defK else if k = 19 then thmK else if k = 20 then opaqueK else if k = 21 then quotK
  else strK

/-- The LREC kinds the object loop reads. -/
def IsObjKind (k : Nat) : Prop := k = 1 ∨ k = 2 ∨ (9 ≤ k ∧ k ≤ 14) ∨ (17 ≤ k ∧ k ≤ 21)

/-! ## The descriptors as words (`pg_line__desc`) -/

/-- The byte offset of LREC kind `k`'s descriptor in `pg_line__desc` (the keys rows' word 3). -/
def kdesc (k : Nat) : Nat :=
  if k = 1 then 0 else if k = 2 then 80 else if k = 9 then 560 else if k = 10 then 160 else if k = 11 then 240
  else if k = 12 then 240 else if k = 13 then 384 else if k = 14 then 640 else if k = 17 then 752
  else if k = 18 then 896 else if k = 19 then 1136 else if k = 20 then 1312 else 1520

/-- Word `i` of `pg_line__desc`, as a natural number. -/
abbrev dw (i : Nat) : Nat := (PgTables.descW.getD i 0#64).toNat

/-- The descriptor's row count (its first long). -/
def nrows (k : Nat) : Nat := dw (kdesc k / 8) % 2 ^ 32

/-- The descriptor's required mask (its second long). -/
def dreq (k : Nat) : Nat := dw (kdesc k / 8) / 2 ^ 32

/-- Row `j`'s seen bit, value kind and LREC byte offset (its words 2, 3: bit | vk << 32, off). -/
def drowBit (k j : Nat) : Nat := dw (kdesc k / 8 + 2 + 4 * j + 2) % 2 ^ 32
def drowVk (k j : Nat) : Nat := dw (kdesc k / 8 + 2 + 4 * j + 2) / 2 ^ 32
def drowOff (k j : Nat) : Nat := dw (kdesc k / 8 + 2 + 4 * j + 3) % 2 ^ 32

/-- Row `j`'s first LREC word. -/
def drowW (k j : Nat) : Nat := drowOff k j / 8

/-! ## The rows seen stand in LREC -/

/-- **A row's value in LREC** at word `o` by value kind `vk` (1 NAT, 2 BOOL, 3 NATLIST, 4 STRING (its bytes
where `StrAt` says only while `fresh`), 5 BINFO, 6 HINTS (words 7, 8), 7 a checked list, dropped). -/
def RowAt (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (lr : List (BitVec 64)) (fresh : Bool)
    (vk o : Nat) (rv : RV) : Prop :=
  if vk = 1 then ∃ n, rv = .nat n ∧ wn lr o = n
  else if vk = 2 then ∃ b, rv = .bool b ∧ wn lr o = b.toNat
  else if vk = 3 then ∃ xs, rv = .nats xs ∧ NatsAt wi (wd lr o) (wn lr (o + 1)) xs
  else if vk = 4 then ∃ s, rv = .str s ∧ wn lr (o + 1) = s.utf8ByteSize ∧ (fresh → StrAt base L wi (wd lr o) s)
  else if vk = 5 then ∃ b, rv = .binfo b ∧ wn lr o = biCode b
  else if vk = 6 then ∃ h, rv = .hints h ∧ wn lr 7 = hCode h ∧ wn lr 8 = hHeight h
  else True

/-- **A row not seen**: its LREC words are still 0. -/
def RowZero (lr : List (BitVec 64)) (vk o : Nat) : Prop :=
  if vk = 3 ∨ vk = 4 then wd lr o = 0#64 ∧ wd lr (o + 1) = 0#64
  else if vk = 6 then wd lr 7 = 0#64 ∧ wd lr 8 = 0#64
  else if vk = 7 then True
  else wd lr o = 0#64

def OEnc (k : Nat) (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (lr : List (BitVec 64))
    (st : (okind k).σ) (seen : Nat) (fresh : Bool) : Prop :=
  (∀ j < nrows k,
    (seen.testBit j = true → RowAt base L wi lr fresh (drowVk k j) (drowW k j) ((okind k).get st j)) ∧
    (seen.testBit j = false → RowZero lr (drowVk k j) (drowW k j) ∧
      (okind k).get st j = (okind k).get (okind k).init j)) ∧
  (fresh = false → ∃ j < nrows k, seen.testBit j = true ∧ drowVk k j = 6)

end ConLecheX86.Prove.F1.PgLine
