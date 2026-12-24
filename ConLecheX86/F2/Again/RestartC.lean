import ConLecheX86.F2.Again.UnresolveC
import ConLecheX86.F2.Again.Wide
import ConLecheX86.F2.Again.Mark
import ConLecheX86.F2.Flush.Rehash.Again2
import ConLecheX86.Prove.Cap16.ZeroSide.Seen
import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Flush.Rehash (SameHot SameGen ZeroOK2)

namespace ConLecheX86.F2.Again

/-- The areas of the text, `(offset from S, bytes)`, in its order, without the instantiation memo's (its length is the input's). -/
def restartAreas : List (Nat × Nat) :=
  [(2490368, 147456), (2785280, 65536), (2850816, 262144), (3145728, 262144), (4194304, 16777216), (20971520, 16777216), (37748736, 16777216), (54525952, 1572864), (56623104, 1081344),
   (67108864, 201326592), (268435456, 8388608), (276824064, 58720256), (520093696, 16777216), (536870912, 16777216), (553648128, 16777216), (587202560, 16777216), (922746880, 134217728),
   (1056964608, 16777216), (2751463424, 134217728), (2885681152, 268435456), (3154116608, 67108864), (7516192768, 33554432), (7549747200, 16777216), (7583301632, 268435456), (58265664, 64),
   (8589934592, 536870912), (9126805504, 67108864), (9193914368, 536870912), (9730785280, 268435456), (9999220736, 268435456)]

/-- The table of the bound variables is the fourth area. -/
abbrev bvarOff : Nat := 3145728

/-- The words of the state block that belong to the store's image (`StoreCells2` without the units and the slots). -/
def StoreWords (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
  ((S + 128#64) ↦₆₄ img.tapp.base) ∗ ((S + 136#64) ↦₆₄ BitVec.ofNat 64 ((img.tapp.n - 1) * 4)) ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 img.tapp.near) ∗
  ((S + 152#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.limit - img.tapp.count)) ∗ ((S + 160#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗
  ((S + 2304#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.n - 1)) ∗ ((S + 2320#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗ ((S + 2360#64) ↦₃₂ 0xF000#32) ∗
  ((S + 192#64) ↦₆₄ img.tlam.base) ∗ ((S + 200#64) ↦₆₄ BitVec.ofNat 64 ((img.tlam.n - 1) * 4)) ∗ ((S + 208#64) ↦₆₄ BitVec.ofNat 64 img.tlam.near) ∗
  ((S + 216#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.limit - img.tlam.count)) ∗ ((S + 224#64) ↦₆₄ BitVec.ofNat 64 img.tlam.limit) ∗
  ((S + 2328#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.n - 1)) ∗ ((S + 2336#64) ↦₆₄ BitVec.ofNat 64 img.tlam.n) ∗
  ((S + 256#64) ↦₆₄ img.tpi.base) ∗ ((S + 264#64) ↦₆₄ BitVec.ofNat 64 ((img.tpi.n - 1) * 4)) ∗ ((S + 272#64) ↦₆₄ BitVec.ofNat 64 img.tpi.near) ∗
  ((S + 280#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.limit - img.tpi.count)) ∗ ((S + 288#64) ↦₆₄ BitVec.ofNat 64 img.tpi.limit) ∗
  ((S + 2344#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.n - 1)) ∗ ((S + 2352#64) ↦₆₄ BitVec.ofNat 64 img.tpi.n)

/-- The units and the hot tables' slots. -/
def StoreArrays (B : BitVec 64) (img : StoreImg2) : SepProp :=
  (X86WP.Heap.pointsToWords32 B img.us) ∗ (ConLecheX86.Prove.Store.pointsToWords32 img.tapp.base img.tapp.slots) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 img.tlam.base img.tlam.slots) ∗ (ConLecheX86.Prove.Store.pointsToWords32 img.tpi.base img.tpi.slots)

/-- The words of the general table (`GenCells` without the slots). -/
def GenWords (S : BitVec 64) (t : GenImg) : SepProp :=
  ((S + 320#64) ↦₆₄ t.base) ∗ ((S + 328#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗ ((S + 336#64) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + 344#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗
    ((S + 352#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 3704#64) ↦₆₄ BitVec.ofNat 64 (61 - t.flg))

theorem storeCells2_words (B S : BitVec 64) (img : StoreImg2) : StoreCells2 B S img = StoreWords S img ∗ StoreArrays B img := by
  unfold StoreCells2 HotCellsApp2 HotCellsLam2 HotCellsPi2 StoreWords StoreArrays
  ac_rfl

theorem genCells_words (S : BitVec 64) (t : GenImg) : GenCells S t = GenWords S t ∗ (t.base ↦₆₄* t.slots) := by
  unfold GenCells GenWords
  ac_rfl

/-- **The words of the state block that the routine and its callees read**: the image's, the general table's, the flush's two bounds `p0`, `s0` as the entry sets them, the places of the bound variables'
table, of the arena and of the instantiation memo with its mask. -/
def StateW (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (tb p0 s0 ib im : BitVec 64) : SepProp :=
  StoreWords S img ∗ GenWords S g ∗ ((S + 2104#64) ↦₆₄ p0) ∗ ((S + 2048#64) ↦₆₄ s0) ∗ ((S + 384#64) ↦₆₄ tb) ∗ ((S + 2144#64) ↦₆₄ B) ∗ ((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im)

/-- Areas with any bytes. -/
def anyAreas (S : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | (o, n) :: l => memRegion (S + BitVec.ofNat 64 o) n ∗ anyAreas S l

/-- Areas of zero words. -/
def zeroWords (S : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | (o, n) :: l => ((S + BitVec.ofNat 64 o) ↦₆₄* List.replicate (n / 8) 0#64) ∗ zeroWords S l

/-- What the caller hands over. -/
structure RsArgs where
  S : BitVec 64
  B : BitVec 64
  /-- the state block's words behind the reading: the copy -/
  ws : List (BitVec 64)
  /-- the store behind the reading, its image and general table -/
  st : Store
  img0 : StoreImg2
  g0 : GenImg
  /-- the image at the give-up: the same places and sizes, other slots, other units where the fold may write -/
  img : StoreImg2
  g : GenImg
  tb : BitVec 64
  p0 : BitVec 64
  s0 : BitVec 64
  ib : BitVec 64
  im : BitVec 64
  /-- the instantiation memo's bytes -/
  n : Nat
  /-- the rest of the state block -/
  Rst : SepProp

variable [XHost]

/-- **The contract of `cap_restart`.** Reservation 32: the pad, a callee's return cell, and `cap_rehash`'s own 16. It has no end but the return: the seven saved
registers of the caller lie in the state block that is lent here, so no give-up could leave from inside. -/
def capRestartC : Contract RsArgs where
  pre x _ := (∃∗ vs : List (BitVec 64), ⌜vs.length = 512⌝ ∗ (x.S ↦₆₄* vs)) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ anyAreas x.S restartAreas ∗ memRegion x.ib x.n ∗
    StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ x.ws.length = 512 ∧ x.ws.getD 263 0#64 = x.p0 ∧ x.ws.getD 256 0#64 = x.s0 ∧
    ((x.S ↦₆₄* x.ws) ⊢ StateW x.S x.B x.img0 x.g0 x.tb x.p0 x.s0 x.ib x.im ∗ x.Rst) ∧
    x.S.toNat % 8 = 0 ∧ x.S.toNat + 10267656192 ≤ 2 ^ 64 ∧ x.tb = x.S + BitVec.ofNat 64 bvarOff ∧
    (((x.im >>> 4) + 1#64) <<< 4).toNat = x.n ∧ x.n % 64 = 0 ∧ 64 ≤ x.n ∧ x.ib.toNat % 8 = 0 ∧ x.ib.toNat + x.n ≤ 2 ^ 64 ∧
    GenImgsOK2 x.st x.img0 x.g0 ∧ ZeroOK2 x.img0 x.g0 ∧ TiledTo2 x.st x.img0.us x.st.top ∧ x.st.top ≤ x.img0.us.length ∧ x.img0.us.length ≤ 2 ^ 32 ∧
    ConLecheX86.F2.Compose.FrPost.FrontMarked.FrontMarks x.st ∧ HalvesZero x.st x.img0.us ∧
    SameBut x.st x.st.top x.img0.us x.img.us ∧ x.img.top = x.img0.top ∧ x.img.limit = x.img0.limit ∧
    SameHot x.img0.tapp x.img.tapp ∧ SameHot x.img0.tlam x.img.tlam ∧ SameHot x.img0.tpi x.img.tpi ∧ SameGen x.g0 x.g
  acc x _ := WrOK x.S 4096 ∧ RdOK (x.S + 57737216#64) 4096 ∧ (∀ p ∈ restartAreas, WrOK (x.S + BitVec.ofNat 64 p.1) p.2) ∧ WrOK x.ib x.n ∧ WideAcc x.B x.S x.img0 ∧ GenAcc x.g0
  post x _ _ := ∃∗ img' : StoreImg2, ∃∗ g' : GenImg, ∃∗ bv : List (BitVec 32),
    ⌜GenImgsOK2 x.st img' g' ∧ Grow2 x.img0 img' ∧ (∀ j, x.st.top ≤ j → img'.us.getD j 0 = x.img.us.getD j 0) ∧ SameHot x.img0.tapp img'.tapp ∧ SameHot x.img0.tlam img'.tlam ∧
      SameHot x.img0.tpi img'.tpi ∧ SameGen x.g0 g' ∧ img'.top = x.img0.top ∧ img'.limit = x.img0.limit ∧ BvarOK x.st ⟨x.tb, bv⟩⌝ ∗
    (StateW x.S x.B img' g' x.tb x.p0 x.s0 x.ib x.im ∗ x.Rst) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ zeroWords x.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv) ∗ (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ StoreArrays x.B img' ∗ (g'.base ↦₆₄* g'.slots)

end ConLecheX86.F2.Again
