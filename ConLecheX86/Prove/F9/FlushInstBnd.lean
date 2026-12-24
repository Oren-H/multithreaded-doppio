import ConLecheX86.Prove.F9.FlushInstW

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreCells StoreImg HotCells HotImg GenCells GenImg BvarCells)
open ConLecheX86.Prove.View (WholeImg keptCellsW wT)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws topW EnvCellsR)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Flush (BndW BndCells)

namespace ConLecheX86.Prove.F9.FlushInst

/-! ## 1. The view's cells with the count and top words split out -/

/-- One hot table's cells without its count word. -/
def HotRest (S o0 o1 o2 o4 : BitVec 64) (t : HotImg) : SepProp :=
  ((S + o0) ↦₆₄ t.base) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 4)) ∗
    ((S + o2) ↦₆₄ BitVec.ofNat 64 (62 - t.lg)) ∗ ((S + o4) ↦₆₄ BitVec.ofNat 64 t.limit) ∗
    ConLecheX86.Prove.Store.pointsToWords32 t.base t.slots

theorem hot_split (S o0 o1 o2 o3 o4 : BitVec 64) (t : HotImg) :
    HotCells S o0 o1 o2 o3 o4 t = (((S + o3) ↦₆₄ BitVec.ofNat 64 t.count) ∗ HotRest S o0 o1 o2 o4 t) := by
  simp only [HotCells, HotRest]
  ac_rfl

/-- T_GEN's cells without its count word. -/
def GenRest (S : BitVec 64) (t : GenImg) : SepProp :=
  ((S + 320#64) ↦₆₄ t.base) ∗ ((S + 328#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + 336#64) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + 352#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 3704#64) ↦₆₄ BitVec.ofNat 64 (61 - t.flg)) ∗
    (t.base ↦₆₄* t.slots)

theorem gen_split (S : BitVec 64) (t : GenImg) :
    GenCells S t = (((S + 344#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗ GenRest S t) := by
  simp only [GenCells, GenRest]
  ac_rfl

/-- The store's cells without the arena top and the three hot counts. -/
def StoreRest (B S : BitVec 64) (img : StoreImg) : SepProp :=
  (B ↦₆₄* img.ws) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    HotRest S 128#64 136#64 144#64 160#64 img.tapp ∗ HotRest S 192#64 200#64 208#64 224#64 img.tlam ∗
    HotRest S 256#64 264#64 272#64 288#64 img.tpi

theorem store_split (B S : BitVec 64) (img : StoreImg) :
    StoreCells B S img = (((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗
      ((S + 152#64) ↦₆₄ BitVec.ofNat 64 img.tapp.count) ∗ ((S + 216#64) ↦₆₄ BitVec.ofNat 64 img.tlam.count) ∗
      ((S + 280#64) ↦₆₄ BitVec.ofNat 64 img.tpi.count) ∗ StoreRest B S img) := by
  simp only [StoreCells, StoreRest, hot_split]
  ac_rfl

/-! ## 2. The six cap words in the outer part's cells -/

section
variable [X86WP.XHost]

/-- **The cap words the boundary test reads, in the outer part's cells**: the small flag, the scratch mark and
the four tables' flush marks, and the rest of the outer cells. The outer part for the cap words gives it. -/
structure CapCells (O : Outer) where
  small : O.O → BitVec 64
  smark : O.O → BitVec 64
  mapp : O.O → BitVec 64
  mlam : O.O → BitVec 64
  mpi : O.O → BitVec 64
  mgen : O.O → BitVec 64
  rest : BitVec 64 → BitVec 64 → St → O.O → SepProp
  cells_eq : ∀ S B σ o, O.cells S B σ o =
    ((((S + 2184#64) ↦₆₄ small o) ∗ ((S + 2056#64) ↦₆₄ smark o) ∗ ((S + 2064#64) ↦₆₄ mapp o) ∗
      ((S + 2072#64) ↦₆₄ mlam o) ∗ ((S + 2080#64) ↦₆₄ mpi o) ∗ ((S + 2088#64) ↦₆₄ mgen o)) ∗ rest S B σ o)
  /-- The outer part's growth keeps the small flag (no declaration step writes `S_SMALL`). -/
  small_grows : ∀ σ o σ' o', O.grows σ o σ' o' → small o' = small o

variable {O : Outer} (K : CapCells O)

/-- **The eleven words of a laid-out state**: five from the store's image, six from the cap words. -/
def bndW (_S _B : BitVec 64) (_σ : St) (g : DG O) : BndW where
  small := K.small g.o
  atop := BitVec.ofNat 64 g.w.img.top
  smark := K.smark g.o
  capp := BitVec.ofNat 64 g.w.img.tapp.count
  mapp := K.mapp g.o
  clam := BitVec.ofNat 64 g.w.img.tlam.count
  mlam := K.mlam g.o
  cpi := BitVec.ofNat 64 g.w.img.tpi.count
  mpi := K.mpi g.o
  cgen := BitVec.ofNat 64 g.w.tv.gen.count
  mgen := K.mgen g.o

variable (M : LMap)

/-- **The view without the eleven words.** -/
def VBW (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ StoreRest B S g.w.img ∗ (BvarCells S g.w.tv.bv ∗ GenRest S g.w.tv.gen) ∗
    EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    ConLecheX86.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ K.rest S B σ g.o ∗
    ⌜ConLecheX86.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝

/-- **The split**: the whole-state view is the eleven words and the rest. -/
theorem v_bndW (S B : BitVec 64) (σ : St) (g : DG O) :
    ConLecheX86.Prove.F9.IfaceWholeM.VW O M S B σ g = (BndCells S (bndW K S B σ g) ∗ VBW K M S B σ g) := by
  have ht : wT.cells S g.w.tv = (BvarCells S g.w.tv.bv ∗ GenCells S g.w.tv.gen) := rfl
  simp only [ConLecheX86.Prove.F9.IfaceWholeM.VW, ConLecheX86.Prove.F9.IfaceWholeM.VRW,
    ConLecheX86.Prove.F9.IfaceWholeM.RestW, ht, store_split, gen_split, K.cells_eq, BndCells, bndW, VBW]
  ac_rfl

end

/-! ## 3. The view part of `flushW` -/

section
variable [X86WP.XHost] (M : LMap) (O : Outer) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

/-- **The view part at the per-map whole view**, from the cap words' cells. -/
def bndSplitW (K : CapCells O) : BndSplit (ConLecheX86.Prove.F9.IfaceWholeM.ifaceWhole M O L) where
  bnd := bndW K
  VB := VBW K M
  v_bnd S B σ g := v_bndW K M S B σ g
  small_grows _ _ _ _ _ _ hg := K.small_grows _ _ _ _ (growsW_o hg)

end

end ConLecheX86.Prove.F9.FlushInst
