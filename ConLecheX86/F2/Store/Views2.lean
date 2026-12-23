import ConLecheX86.F2.Store.Store2
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Hand.Prove.Store.HomeRange
import ConLecheX86.Hand.Prove.Store.HotNear
import X86WP.Heap.Store

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

/-! ## Units and 64-bit words -/

/-- The 64-bit value of a load at unit `j` of a unit list: unit `j` in the low half, unit `j+1` in the high half. -/
def u64At (us : List (BitVec 32)) (j : Nat) : BitVec 64 := (us.getD (j + 1) 0) ++ (us.getD j 0)

def hdrAt (us : List (BitVec 32)) (j : Nat) : BitVec 64 := (us.getD j 0).setWidth 64

/-! ## The fields of a node, second form -/

def FieldsOK2 (us : List (BitVec 32)) (h : Nat) : Node → Prop
  | .e (.app f a) => us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 a
  | .e (.lam t b) => us.getD (h + 1) 0 = BitVec.ofNat 32 t ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b
  | .e (.forallE t b) => us.getD (h + 1) 0 = BitVec.ofNat 32 t ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b
  | .e (.letE t v b) => u64At us (h + 2) = pack t v ∧ u64At us (h + 6) = pack b 0
  | .e (.sort u) => u64At us (h + 2) = pack u 0
  | .e (.const n us') => u64At us (h + 2) = pack n us'
  | .e (.fvar i ty) => u64At us (h + 2) = pack i ty
  | .e (.bvar i) => u64At us (h + 2) = BitVec.ofNat 64 i
  | .e (.proj sn i e) => u64At us (h + 2) = pack sn e ∧ u64At us (h + 6) = BitVec.ofNat 64 i
  | .e (.strLit s) => u64At us (h + 2) = pack s 0
  | .e (.natLit v) => v < 2 ^ 64 → u64At us (h + 2) = BitVec.ofNat 64 v
  | .l (.succ u) => u64At us (h + 2) = pack u 0
  | .l (.max u v) | .l (.imax u v) => u64At us (h + 2) = pack u v
  | .l (.param n) => u64At us (h + 2) = pack n 0
  | .l .zero => True
  | .ls hs => u64At us (h + 2) = BitVec.ofNat 64 hs.length ∧
      ∀ i (hi : i < hs.length), (us.getD (h + 4 + i) 0).toNat = hs[i]
  | .n .anonymous => True
  | .n (.str p s) => u64At us (h + 2) = pack p s
  | .n (.num p k) => u64At us (h + 2) = pack p 0 ∧ u64At us (h + 6) = BitVec.ofNat 64 k
  | .s x => u64At us (h + 2) = BitVec.ofNat 64 x.utf8ByteSize ∧
      ∀ j, j < (x.utf8ByteSize + 7) / 8 →
        u64At us (h + 4 + 2 * j) = BitVec.ofNat 64 (bytesLE ((x.toUTF8.toList.drop (8 * j)).take 8))
  | .bs b => u64At us (h + 2) = BitVec.ofNat 64 b.size ∧
      ∀ j, j < (b.size + 7) / 8 →
        u64At us (h + 4 + 2 * j) = BitVec.ofNat 64 (bytesLE ((b.toList.drop (8 * j)).take 8))

/-! ## Bit 11 of a header unit -/

/-- Bit 11 (F_FVR) of the header unit of node `j`. -/
def bit11 (us : List (BitVec 32)) (j : Nat) : Bool := decide (fld (hdrAt us j) 11 1 = 1)

/-- Bit 11 of a header word `w` for the node `v` is the function of its children's bits in `us` that the makers
compute: an application's bit is the OR of its children's, a binder's the OR of type and body, a `let`'s of the
three, a projection's its structure's, a free variable's `8 ≤ idx`, a natural literal's `2^64 ≤ v` (the F_BIGNAT
fact `NatBitOK`), every other expression node's 0. A node that is not an expression has no clause. -/
def FvrW (w : BitVec 64) (us : List (BitVec 32)) : Node → Prop
  | .e (.app f a) => decide (fld w 11 1 = 1) = (bit11 us f || bit11 us a)
  | .e (.lam t b) => decide (fld w 11 1 = 1) = (bit11 us t || bit11 us b)
  | .e (.forallE t b) => decide (fld w 11 1 = 1) = (bit11 us t || bit11 us b)
  | .e (.letE t v b) => decide (fld w 11 1 = 1) = (bit11 us t || bit11 us v || bit11 us b)
  | .e (.proj _ _ e) => decide (fld w 11 1 = 1) = bit11 us e
  | .e (.fvar i _) => decide (fld w 11 1 = 1) = decide (8 ≤ i)
  | .e (.natLit v) => decide (fld w 11 1 = 1) = decide (2 ^ 64 ≤ v)
  | .e _ => decide (fld w 11 1 = 1) = false
  | _ => True

/-! ## The arena, second form -/

/-- The arena units `us` (unit `j` at `B + 4j`, `j < cap`) stand for the store's nodes: the length is the capacity in
units, units 0 and 1 hold 0, and every node's header unit and fields are as `HdrOK` and `FieldsOK2` say. -/
structure ArenaOK2 (st : Store) (us : List (BitVec 32)) : Prop where
  len : us.length = st.cap
  unit0 : us.getD 0 0 = 0
  unit1 : us.getD 1 0 = 0
  node : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent →
    HdrOK (hdrAt us h) ent.node ent.hdr (st.resBit h) ∧ FieldsOK2 us h ent.node
  /-- Bit 11 of every node's header unit. -/
  fvr : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → FvrW (hdrAt us h) us ent.node

/-! ## The image of the whole store, second form -/

/-- The machine image of the store, second form: arena units, the arena's top and limit words (in units), the hot
tables. -/
structure StoreImg2 where
  us : List (BitVec 32)
  top : Nat
  limit : Nat
  tapp : HotImg
  tlam : HotImg
  tpi : HotImg

def HotCellsApp2 (S : BitVec 64) (t : HotImg) : SepProp :=
  HotCells S 128#64 136#64 144#64 152#64 160#64 { t with count := t.limit - t.count } ∗ ((S + 2304#64) ↦₆₄ BitVec.ofNat 64 (t.n - 1)) ∗
    ((S + 2320#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 2360#64) ↦₃₂ 0xF000#32)

def HotCellsLam2 (S : BitVec 64) (t : HotImg) : SepProp :=
  HotCells S 192#64 200#64 208#64 216#64 224#64 { t with count := t.limit - t.count } ∗ ((S + 2328#64) ↦₆₄ BitVec.ofNat 64 (t.n - 1)) ∗
    ((S + 2336#64) ↦₆₄ BitVec.ofNat 64 t.n)

def HotCellsPi2 (S : BitVec 64) (t : HotImg) : SepProp :=
  HotCells S 256#64 264#64 272#64 280#64 288#64 { t with count := t.limit - t.count } ∗ ((S + 2344#64) ↦₆₄ BitVec.ofNat 64 (t.n - 1)) ∗
    ((S + 2352#64) ↦₆₄ BitVec.ofNat 64 t.n)

/-- The cells of the store, second form: arena units at `B` (`r15`), state block `S` (`r14`): `S_ARENA_TOP` 72,
`S_ARENA_LIMIT` 80 (both in units), `S_ARENA_LIMIT_APP` 88 = the limit less `NW_APP` = 3 (in units, Nat
subtraction), T_APP (`HotCellsApp2`), T_LAM (`HotCellsLam2`), T_PI (`HotCellsPi2`). -/
def StoreCells2 (B S : BitVec 64) (img : StoreImg2) : SepProp :=
  (X86WP.Heap.pointsToWords32 B img.us) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗
    ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- **The place behind the younger child** of an application, a lambda or an arrow: three units on from it (these three
kinds have three units; no other child can be stepped over). -/
def placeApp : Node → Nat
  | .e (.app x y) => max x y + 3
  | .e (.lam x y) => max x y + 3
  | .e (.forallE x y) => max x y + 3
  | _ => 0

/-- The node is a let. -/
def _root_.ConLecheX86.Model.Node.isLet : Node → Bool
  | .e (.letE _ _ _) => true
  | _ => false

/-- **What stands behind the younger child, below the top.** `three`: behind a node of three units two more units are there
to be read, and a node begins at the unit behind it, or that unit's tag byte is 0. `lets` (a let behind its youngest child
begins at an even unit): behind a node of three units or a let a node begins at the unit `e` behind it, or that unit is 0
and, when `e` is odd, a node begins at `e + 1` or the tag byte there is 0. -/
structure BehindOK (st : Store) (us : List (BitVec 32)) : Prop where
  three : ∀ (y : Handle) (v : Node), st.node? y = some v → v.small = true → y + 3 < st.top →
    y + 6 ≤ us.length ∧ ((∃ w, st.node? (y + 3) = some w) ∨ (us.getD (y + 3) 0).toNat % 256 = 0)
  lets : ∀ (y : Handle) (v : Node), st.node? y = some v → (v.small = true ∨ v.isLet = true) → y + v.units < st.top →
    (∃ w, st.node? (y + v.units) = some w) ∨ (us.getD (y + v.units) 0 = 0 ∧
      ((y + v.units) % 2 = 1 → y + v.units + 1 < st.top →
        (∃ w, st.node? (y + v.units + 1) = some w) ∨ (us.getD (y + v.units + 1) 0).toNat % 256 = 0))

structure StoreImgOK2 (st : Store) (img : StoreImg2) : Prop where
  wf2 : st.WF2
  arena : ArenaOK2 st img.us
  top : img.top = st.top
  limit : img.limit = st.cap
  tapp : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx (ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL img.tapp)
    (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) st img.tapp
  tlam : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx keyLam (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) st
    img.tlam
  tpi : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx keyPi (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) st
    img.tpi
  behind : BehindOK st img.us

/-- M1's `WF` of an image's store (a `WF2` store is a `WF` store). -/
theorem StoreImgOK2.wf {st : Store} {img : StoreImg2} (h : StoreImgOK2 st img) : st.WF := h.wf2.toWF

structure Grow2 (img img' : StoreImg2) : Prop where
  len : img'.us.length = img.us.length
  old : ∀ j, j < img.top → img'.us.getD j 0 = img.us.getD j 0
  top : img.top ≤ img'.top
  tabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg

/-- **A made node's cache word is 0**: a NEW node `h` that is not 12 bytes has its
word `w` (`w = 2`: T1 | T2 of an expression node, a name's declaration word; `w = 3`: a constant's second cache word)
equal to 0, i.e. units `h + 2w` and `h + 2w + 1`. A hit asks nothing. -/
def Fresh02 (img img' : StoreImg2) (h w : Nat) : Prop := img.top ≤ h → u64At img'.us (h + 2 * w) = 0

/-- **The pad of a made node is 0**: a NEW node placed ABOVE the old top (a node that is not 12 bytes at an odd top)
leaves the old top's unit 0 (`st_gen_fix.s:144`, `st_mk_llist.s:57`, ...: `movl $0, (%r15,top,4)` before the
placement). -/
def Pad02 (img img' : StoreImg2) (h : Nat) : Prop := img.top < h → img'.us.getD img.top 0 = 0

/-! ## The tiling with pads (the rehash and flush walk) -/

inductive Tiles2 (st : Store) (us : List (BitVec 32)) : Nat → Nat → Prop where
  | refl (a : Nat) : Tiles2 st us a a
  | node (a b : Nat) (ent : Entry) : st.nodes[a]? = some ent → Tiles2 st us (a + ent.node.units) b →
      Tiles2 st us a b
  | pad (a b : Nat) : a % 2 = 1 → st.nodes[a]? = none → (us.getD a 0).toNat % 256 = 0 → Tiles2 st us (a + 1) b →
      Tiles2 st us a b

def TiledTo2 (st : Store) (us : List (BitVec 32)) (PT : Nat) : Prop := Tiles2 st us 2 PT

/-! ## The side tables T1M and T2M (forgetting, 8-byte slots `key32 | value32 << 32`) -/

/-- The image of one side table: the slots' base, `lg` (capacity `2 ^ lg`), the count and limit words, the slots. -/
structure SideImg where
  base : BitVec 64
  lg : Nat
  count : Nat
  limit : Nat
  slots : List (BitVec 64)

namespace SideImg
def n (t : SideImg) : Nat := 2 ^ t.lg
/-- Slot `i`'s word (`0` = empty). -/
def slot (t : SideImg) (i : Nat) : BitVec 64 := t.slots.getD i 0
/-- Slot `i`'s key (the low half) and value (the high half). -/
def key (t : SideImg) (i : Nat) : Nat := (t.slot i).toNat % 2 ^ 32
def val (t : SideImg) (i : Nat) : Nat := (t.slot i).toNat / 2 ^ 32
/-- The home slot of a handle: the top `lg` bits of `h * HC_BIN` (`((h * HC) >> (61 - lg)) & -8` is `8 *` it). -/
def home (t : SideImg) (h : Nat) : Nat := (HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - t.lg)
def walk (t : SideImg) (x d : Nat) : Nat := (x + d) % t.n
def occ (t : SideImg) : Nat := ((List.range t.n).filter (fun i => t.slot i != 0)).length
/-- The probe of `h` from its home: the first slot that is empty or holds key `h` (at most `n` steps). -/
def findAux (t : SideImg) (h : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, d =>
    let i := t.walk (t.home h) d
    if t.slot i = 0 then none else if t.key i = h then some i else t.findAux h fuel (d + 1)
def find (t : SideImg) (h : Nat) : Option Nat := t.findAux h t.n 0
/-- The machine's answer for `h`: the value of its slot, `0` when absent (a value is never 0: a handle). -/
def get (t : SideImg) (h : Nat) : Nat := match t.find h with | some i => t.val i | none => 0
end SideImg

/-- The cells of a side table at the five state-block words `o0..o4` of `S` (base, wrap mask `(n-1)*8`, shift
`61 - lg`, count, limit: R0's `S_T1M_*` 1536.., `S_T2M_*` 1496..) and its slots. -/
def SideCells (S o0 o1 o2 o3 o4 : BitVec 64) (t : SideImg) : SepProp :=
  ((S + o0) ↦₆₄ t.base) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + o2) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + o3) ↦₆₄ BitVec.ofNat 64 t.count) ∗
    ((S + o4) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ (t.base ↦₆₄* t.slots)

def T1MCells (S : BitVec 64) (t : SideImg) : SepProp := SideCells S 1536#64 1544#64 1552#64 1560#64 1568#64 t
def T2MCells (S : BitVec 64) (t : SideImg) : SepProp := SideCells S 1496#64 1504#64 1512#64 1520#64 1528#64 t

/-- **What every function of a side table keeps**: the geometry, the count of
occupied slots at most the limit, below the capacity (an empty slot exists: every probe ends), an occupied slot's key
is a handle (`≠ 0`), no address wraps. -/
structure SideOK (t : SideImg) : Prop where
  lg_pos : 1 ≤ t.lg
  lg_le : t.lg ≤ 31
  len : t.slots.length = t.n
  count : t.count = t.occ
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  key_pos : ∀ i, i < t.n → t.slot i ≠ 0 → t.key i ≠ 0
  wrap : t.base.toNat + 8 * t.slots.length < 2 ^ 64

/-- **The view of a side table to the model's memo** `m` (handle ↦ handle; the model's T1 or T2 restricted to the
12-byte nodes, `small`): the machine's answer is the model's, for every 12-byte node of the store, and the table
holds only 12-byte nodes' keys, each at most once on its probe chain. The model's table forgets by count only, so this view names no handle number beyond the probe's own. -/
structure SideView (st : Store) (m : Handle → Option Handle) (t : SideImg) : Prop where
  ok : SideOK t
  small : ∀ i, i < t.n → t.slot i ≠ 0 → ∃ v, st.node? (t.key i) = some v ∧ v.small = true
  get : ∀ (h : Handle) (v : Node), st.node? h = some v → v.small = true →
    (t.get h = 0 ∧ m h = none) ∨ (∃ x, t.get h = x ∧ x ≠ 0 ∧ m h = some x)
  uniq : ∀ i j, i < t.n → j < t.n → t.slot i ≠ 0 → t.slot j ≠ 0 → t.key i = t.key j → i = j

end ConLecheX86.Prove.Store
