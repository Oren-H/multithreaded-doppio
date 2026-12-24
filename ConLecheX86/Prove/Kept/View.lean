import ConLecheX86.Prove.Store.Views
import X86WP.Heap.Field
import ConLecheX86.Prove.Kept.Path
import X86WP.Policy

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

/-! ## Halves of a word (the u32 that a 4-byte load at byte 0 or 4 reads), in the normaliser's form -/

/-- The low half of a word. -/
abbrev lo32 (w : BitVec 64) : Nat := X86WP.Heap.fld w.toNat 0 32
/-- The high half of a word. -/
abbrev hi32 (w : BitVec 64) : Nat := X86WP.Heap.fld w.toNat 32 32

/-- A machine u32 slot read as a handle: `0` is no entry. -/
def dec32 (v : Nat) : Option Nat := if v = 0 then none else some v

/-! ## The tower flag -/

/-- S_EAGER (R0 1240): the whole word, 0 (plain tower) or 1 (eager tower). -/
def TowerCell (S : BitVec 64) (e : Bool) : SepProp :=
  (S + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat

/-! ## T1 / T2: the halves of an expression node's cache word (word 2) -/

/-- The image of the X-map and the X-records. -/
structure XImg where
  mbase : BitVec 64
  lg : Nat
  count : Nat
  limit : Nat
  slots : List (BitVec 64)
  rbase : BitVec 64
  top : Nat
  recs : List (BitVec 64)
  /-- `S_XREC_LIMIT` (state word `S + 2152`): the number of X-records of the area (cap16: `C_XREC` in the
  full map, `C_XREC_SM` in the small map); a new record needs `top < rlim` -/
  rlim : Nat
  /-- the table's kind: a key's path is a node's (`Path.node`), else it goes on from the top `lg` bits of `h * HC` (`Path.line`) -/
  ord : Bool := false

namespace XImg

def n (t : XImg) : Nat := 2 ^ t.lg
def slot (t : XImg) (i : Nat) : BitVec 64 := t.slots.getD i 0#64
/-- The `d`-th place of the path of a key. -/
def place (t : XImg) (h d : Nat) : Nat := Path.place t.ord t.lg h d
/-- So many steps of any path meet every place. -/
def len (t : XImg) : Nat := 1040 + t.n
theorem place_lt (t : XImg) (h d : Nat) : t.place h d < t.n := Path.place_lt _ _ _ _
/-- In a table without order the path goes round the table. -/
theorem place_succ (t : XImg) (hord : t.ord = false) (h d : Nat) : t.place h (d + 1) = (t.place h d + 1) % t.n := by
  unfold place; rw [hord]; exact Path.line_succ _ _ _
/-- The number of occupied slots. -/
def occ (t : XImg) : Nat := ((List.range t.n).filter (fun i => t.slot i != 0#64)).length

/-- The probe from the `d`-th place with `f` steps left: the first slot on the path that is empty (`none`) or
holds `h` in its low half (`some i`). -/
def findAux (t : XImg) (h : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, d =>
    if t.slot (t.place h d) = 0#64 then none
    else if lo32 (t.slot (t.place h d)) = h then some (t.place h d)
    else t.findAux h f (d + 1)

/-- The machine's probe of key `h`: the slot that holds it, if the chain reaches it before an empty slot. -/
def find (t : XImg) (h : Nat) : Option Nat := t.findAux h t.len 0

def recAt (t : XImg) (x k : Nat) : Nat := X86WP.Heap.fld (t.recs.getD (4 * x + k / 2) 0#64).toNat (32 * (k % 2)) 32

def xslot (e : Bool) (f : Nat) : Option Nat :=
  if e then (if f = 0 then some 3 else if f = 2 then some 2 else if f = 3 then some 4
    else if f = 1 then some 5 else none)
  else (if f = 0 then some 0 else if f = 1 then some 1 else none)

/-- **`kr_x_get`'s answer**: slot `k` of the key's record, `0` when the pair is not kept or the key has no
record. -/
def get (t : XImg) (e : Bool) (f h : Nat) : Nat :=
  match xslot e f with
  | none => 0
  | some k =>
    match t.find h with
    | none => 0
    | some i => t.recAt (hi32 (t.slot i)) k

end XImg

/-- The cells of the X-map and the X-records: eight state-block words (cap16: `S_XREC_LIMIT` at `S + 2152`
is the eighth) and the two lists. -/
def XCells (S : BitVec 64) (t : XImg) : SepProp :=
  ((S + 552#64) ↦₆₄ BitVec.ofNat 64 t.top) ∗ ((S + 560#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + 568#64) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + 576#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗
    ((S + 584#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 880#64) ↦₆₄ t.mbase) ∗ ((S + 888#64) ↦₆₄ t.rbase) ∗
    ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 t.rlim) ∗ (t.mbase ↦₆₄* t.slots) ∗ (t.rbase ↦₆₄* t.recs)

def cXrec : Nat := 2 ^ 29

structure XOK (t : XImg) : Prop where
  lg_pos : 4 ≤ t.lg
  lg_le : t.lg ≤ 31
  len : t.slots.length = t.n
  count : t.count = t.occ
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  idx : ∀ i, i < t.n → t.slot i ≠ 0#64 → hi32 (t.slot i) < t.top
  top_pos : 1 ≤ t.top
  top_le : t.top ≤ t.rlim
  rlim_le : t.rlim ≤ cXrec
  rlen : t.recs.length = 4 * t.rlim
  mwrap : t.mbase.toNat + 8 * t.slots.length < 2 ^ 64
  rwrap : t.rbase.toNat + 8 * t.recs.length < 2 ^ 64
  /-- a key of the X-map has the path of a node -/
  ord : t.ord = true
  /-- an occupied slot's key is a node's name -/
  key : ∀ i, i < t.n → t.slot i ≠ 0#64 → lo32 (t.slot i) ≠ 0

/-- The record top is at most `C_XREC` (cap16: through `S_XREC_LIMIT ≤ C_XREC`). -/
theorem XOK.top_le_c {t : XImg} (h : XOK t) : t.top ≤ cXrec := Nat.le_trans h.top_le h.rlim_le

structure PairImg where
  base : BitVec 64
  lg : Nat
  ws : List (BitVec 64)

namespace PairImg

def n (p : PairImg) : Nat := 2 ^ p.lg
/-- The key qword of an ordered pair of handles. -/
def key (a b : Nat) : BitVec 64 := BitVec.ofNat 64 (a + 2 ^ 32 * b)
/-- The set of a key (the machine's byte offset is `32 *` it): bits 32 and up of the key times the sign-extended 32-bit multiplier. -/
def set (p : PairImg) (a b : Nat) : Nat := (18446744072069020081#64 * key a b).toNat / 2 ^ 32 % 2 ^ p.lg
def word (p : PairImg) (j : Nat) : BitVec 64 := p.ws.getD j 0#64

/-- One way's answer: its value byte plus 1 if its key is `key a b` and its tower byte is `e`. -/
def wayRead (p : PairImg) (o : Nat) (e : Bool) (a b : Nat) : Option Nat :=
  if p.word o = key a b ∧ X86WP.Heap.fld (p.word (o + 1)).toNat 8 8 = e.toNat then
    some (X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 + 1)
  else none

/-- **`pm_get`'s answer**: way 0, else way 1, of the key's set; `0` = no entry. -/
def get (p : PairImg) (e : Bool) (a b : Nat) : Nat :=
  match p.wayRead (4 * p.set a b) e a b with
  | some v => v
  | none => match p.wayRead (4 * p.set a b + 2) e a b with
    | some v => v
    | none => 0

/-- One way's answer in a phase: its value byte plus 1 if its key is `key a b`, its tower byte `2 + e` and its upper half the
generation `g`. -/
def wayReadP (p : PairImg) (o : Nat) (e : Bool) (g a b : Nat) : Option Nat :=
  if p.word o = key a b ∧ X86WP.Heap.fld (p.word (o + 1)).toNat 8 8 = 2 + e.toNat ∧ hi32 (p.word (o + 1)) = g then
    some (X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 + 1)
  else none

/-- **The phase probe's answer**: way 0, else way 1, of the key's set; `0` = no entry of the generation `g`. -/
def getP (p : PairImg) (e : Bool) (g a b : Nat) : Nat :=
  match p.wayReadP (4 * p.set a b) e g a b with
  | some v => v
  | none => match p.wayReadP (4 * p.set a b + 2) e g a b with
    | some v => v
    | none => 0

end PairImg

def PairCells (S : BitVec 64) (p : PairImg) : SepProp :=
  ((S + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - p.lg)) ∗ ((S + 896#64) ↦₆₄ p.base) ∗ (p.base ↦₆₄* p.ws) ∗
    ((S + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ p.lg - 1) * 32))

/-- The geometry of the PAIR. -/
structure PairOK (p : PairImg) : Prop where
  lg_le : p.lg ≤ 26
  len : p.ws.length = 4 * p.n
  wrap : p.base.toNat + 8 * p.ws.length < 2 ^ 64

end ConLecheX86.Prove.Kept
