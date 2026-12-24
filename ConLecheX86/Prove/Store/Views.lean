-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
import ConLecheX86.M1.Store
import X86WP.Heap.Extra
import ConLecheX86.Prove.Store.WordsAt
open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

/-! ## Layout constants -/

def tagOf : Node → Nat
  | .e (.bvar _) => 1 | .e (.fvar ..) => 2 | .e (.sort _) => 3 | .e (.const ..) => 4
  | .e (.app ..) => 5 | .e (.lam ..) => 6 | .e (.forallE ..) => 7 | .e (.letE ..) => 8
  | .e (.natLit _) => 9 | .e (.strLit _) => 10 | .e (.proj ..) => 11
  | .l .zero => 16 | .l (.succ _) => 17 | .l (.max ..) => 18 | .l (.imax ..) => 19 | .l (.param _) => 20
  | .ls _ => 21 | .n .anonymous => 24 | .n (.str ..) => 25 | .n (.num ..) => 26 | .s _ | .bs _ => 28

/-- The golden-ratio multiplier of the intern tables (R0 `HC_BIN`). -/
def HC : BitVec 64 := 11400714819323198485#64

/-- Two 32-bit handles in one word, `x` in the low half. -/
def pack (x y : Nat) : BitVec 64 := BitVec.ofNat 64 (x + y * 2 ^ 32)

/-! ## The header word (word 0 of a node): the fields the model fixes, as arithmetic on `toNat` -/

/-- Field `[lo, lo+n)` of a word. -/
def fld (w : BitVec 64) (lo n : Nat) : Nat := w.toNat / 2 ^ lo % 2 ^ n

/-- The header word `w` stands for node `v` with derived header `hd` and F_RES bit `res`. -/
structure HdrOK (w : BitVec 64) (v : Node) (hd : Hdr) (res : Bool) : Prop where
  tag : fld w 0 8 = tagOf v
  fv : (fld w 8 1 = 1) = (hd.fv = true)
  lp : (fld w 9 1 = 1) = (hd.lp = true)
  /-- F_NRES: bit 10 is set iff the node may NOT resolve, i.e. its F_RES bit is clear. -/
  nres : (fld w 10 1 = 1) = (res = false)
  lbr : fld w 16 16 = hd.lbr

/-- Bytes as a little-endian number. -/
def bytesLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesLE bs

/-- Words `h+1 ..` of the arena stand for the fields of `v` (cache words are not fields: free here). -/
def FieldsOK (ws : List (BitVec 64)) (h : Nat) : Node → Prop
  | .e (.app f a) => ws.getD (h + 1) 0 = pack f a
  | .e (.lam t b) => ws.getD (h + 1) 0 = pack t b
  | .e (.forallE t b) => ws.getD (h + 1) 0 = pack t b
  | .e (.letE t v b) => ws.getD (h + 1) 0 = pack t v ∧ ws.getD (h + 3) 0 = pack b 0
  | .e (.sort u) => ws.getD (h + 1) 0 = pack u 0
  | .e (.const n us) => ws.getD (h + 1) 0 = pack n us
  | .e (.fvar i ty) => ws.getD (h + 1) 0 = pack i ty
  | .e (.bvar i) => ws.getD (h + 1) 0 = BitVec.ofNat 64 i
  | .e (.proj sn i e) => ws.getD (h + 1) 0 = pack sn e ∧ ws.getD (h + 3) 0 = BitVec.ofNat 64 i
  | .e (.strLit s) => ws.getD (h + 1) 0 = pack s 0
  | .e (.natLit v) => v < 2 ^ 64 → ws.getD (h + 1) 0 = BitVec.ofNat 64 v
  | .l (.succ u) => ws.getD (h + 1) 0 = pack u 0
  | .l (.max u v) | .l (.imax u v) => ws.getD (h + 1) 0 = pack u v
  | .l (.param n) => ws.getD (h + 1) 0 = pack n 0
  | .l .zero => True
  | .ls us => ws.getD (h + 1) 0 = BitVec.ofNat 64 us.length ∧
      ∀ i (hi : i < us.length), (ws.getD (h + 2 + i / 2) 0).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 = us[i]
  | .n .anonymous => True
  | .n (.str p s) => ws.getD (h + 1) 0 = pack p s
  | .n (.num p k) => ws.getD (h + 1) 0 = pack p 0 ∧ ws.getD (h + 3) 0 = BitVec.ofNat 64 k
  | .s x => ws.getD (h + 1) 0 = BitVec.ofNat 64 x.utf8ByteSize ∧
      ∀ j, j < (x.utf8ByteSize + 7) / 8 →
        ws.getD (h + 2 + j) 0 = BitVec.ofNat 64 (bytesLE ((x.toUTF8.toList.drop (8 * j)).take 8))
  | .bs b => ws.getD (h + 1) 0 = BitVec.ofNat 64 b.size ∧
      ∀ j, j < (b.size + 7) / 8 →
        ws.getD (h + 2 + j) 0 = BitVec.ofNat 64 (bytesLE ((b.toList.drop (8 * j)).take 8))

/-! ## The arena -/

/-- The arena words `ws` (word `j` at `B + 8j`, `j < cap`) stand for the store's nodes. -/
structure ArenaOK (st : Store) (ws : List (BitVec 64)) : Prop where
  len : ws.length = st.cap
  node : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent →
    HdrOK (ws.getD h 0) ent.node ent.hdr (st.resBit h) ∧ FieldsOK ws h ent.node

/-- The keys of the three binary tables (word 1 of the node). -/
def keyApp : Node → Option (BitVec 64) | .e (.app f a) => some (pack f a) | _ => none
def keyLam : Node → Option (BitVec 64) | .e (.lam t b) => some (pack t b) | _ => none
def keyPi : Node → Option (BitVec 64) | .e (.forallE t b) => some (pack t b) | _ => none

structure HotImg where
  base : BitVec 64
  lg : Nat
  count : Nat
  limit : Nat
  slots : List (BitVec 32)
  /-- How many places the near homes of a key may lie in: the first home in T_LAM and T_PI, the homes 1 to 3 in T_APP. -/
  near : Nat := 2 ^ lg

namespace HotImg
def n (t : HotImg) : Nat := 2 ^ t.lg
/-- The handle in slot `i` (`0` = empty). -/
def slot (t : HotImg) (i : Nat) : Nat := (t.slots.getD i 0).toNat
/-- The home slot of a key: `(HC * key) >> (64 - lg)`; the machine's byte offset is `4 *` it. -/
def home (t : HotImg) (k : BitVec 64) : Nat := (HC * k).toNat / 2 ^ (64 - t.lg)
def walk (t : HotImg) (x d : Nat) : Nat := (x + d) % t.n
def occ (t : HotImg) : Nat := ((List.range t.n).filter (fun i => t.slot i != 0)).length
/-- The machine's miss path: slot `i` gets handle `h`, the count word + 1. -/
def put (t : HotImg) (i h : Nat) : HotImg :=
  { t with count := t.count + 1, slots := t.slots.set i (BitVec.ofNat 32 h) }
end HotImg

structure HotOK (keyOf : Node → Option (BitVec 64)) (st : Store) (t : HotImg) : Prop where
  lg_pos : 1 ≤ t.lg
  lg_le : t.lg ≤ 56
  len : t.slots.length = t.n
  count : t.count = t.occ
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0 → ∃ v, st.node? (t.slot i) = some v ∧ (keyOf v).isSome
  complete : ∀ (h : Handle) (v : Node) (k : BitVec 64), st.node? h = some v → keyOf v = some k →
    ∃ d, d < t.n ∧ t.slot (t.walk (t.home k) d) = h ∧ ∀ e, e < d → t.slot (t.walk (t.home k) e) ≠ 0

/-! ## The image of the whole store and its cells -/

/-- The machine image of the store: arena words, the arena's top and limit words, the hot tables.
(T_GEN and the bvar table join when their state-block rows are fixed.) -/
structure StoreImg where
  ws : List (BitVec 64)
  top : Nat
  limit : Nat
  tapp : HotImg
  tlam : HotImg
  tpi : HotImg

/-- The cells of one hot table: five state-block words at literal offsets `o0..o4` of `S` (base, wrap mask
`(cap-1)*4`, shift `62 - lg`, count, limit: R0's `S_T*_*`), and its slots. -/
def HotCells (S o0 o1 o2 o3 o4 : BitVec 64) (t : HotImg) : SepProp :=
  ((S + o0) ↦₆₄ t.base) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 4)) ∗
    ((S + o2) ↦₆₄ BitVec.ofNat 64 (62 - t.lg)) ∗ ((S + o3) ↦₆₄ BitVec.ofNat 64 t.count) ∗
    ((S + o4) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ (t.base ↦₃₂* t.slots)

/-- The cells of the store, arena base `B` (`r15`), state block `S` (`r14`). Offsets: R0's `S_ARENA_TOP` 72,
`S_ARENA_LIMIT` 80, `S_TAPP_*` 128.., `S_TLAM_*` 192.., `S_TPI_*` 256... -/
def StoreCells (B S : BitVec 64) (img : StoreImg) : SepProp :=
  (B ↦₆₄* img.ws) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗
    ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    HotCells S 128#64 136#64 144#64 152#64 160#64 img.tapp ∗
    HotCells S 192#64 200#64 208#64 216#64 224#64 img.tlam ∗
    HotCells S 256#64 264#64 272#64 280#64 288#64 img.tpi

/-- The image stands for the store. -/
structure StoreImgOK (st : Store) (img : StoreImg) : Prop where
  wf : st.WF
  arena : ArenaOK st img.ws
  top : img.top = st.top
  limit : img.limit = st.cap
  tapp : HotOK keyApp st img.tapp
  tlam : HotOK keyLam st img.tlam
  tpi : HotOK keyPi st img.tpi

structure Grow (img img' : StoreImg) : Prop where
  len : img'.ws.length = img.ws.length
  old : ∀ j, j < img.top → img'.ws.getD j 0 = img.ws.getD j 0
  top : img.top ≤ img'.top
  tabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg

def Fresh0 (img img' : StoreImg) (h w : Nat) : Prop := img.top ≤ h → img'.ws.getD (h + w) 0 = 0

end ConLecheX86.Prove.Store
