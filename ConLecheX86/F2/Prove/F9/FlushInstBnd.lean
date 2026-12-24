import ConLecheX86.F2.Prove.F9.FlushInstW
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.DeclStepInl
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.Prove.F9.FlushInstBnd
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 HotCells HotImg GenCells GenImg BvarCells HotCellsLam2 HotCellsPi2)
open ConLecheX86.F2.Prove.View (WholeImg keptCellsW wT)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR topW)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Flush (BndW BndCells)

namespace ConLecheX86.F2.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.FlushInst

/-! ## 1. The view's cells with the count and top words split out -/

/-- A hot table's cells (T_APP, T_LAM, T_PI) without the word that counts the room left: base, wrap mask, how many places the near
homes may lie in, limit, slots. -/
def HotRest (S o0 o1 o2 o4 : BitVec 64) (t : HotImg) : SepProp :=
  ((S + o0) ↦₆₄ t.base) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 4)) ∗ ((S + o2) ↦₆₄ BitVec.ofNat 64 t.near) ∗
    ((S + o4) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ (ConLecheX86.Prove.Store.pointsToWords32 t.base t.slots)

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
def StoreRest (B S : BitVec 64) (img : StoreImg2) : SepProp :=
  (X86WP.Heap.pointsToWords32 B img.us) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    (ConLecheX86.F2.Prove.F9.FlushInst.HotRest S 128#64 136#64 144#64 160#64 img.tapp ∗ ((S + 2304#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.n - 1)) ∗
      ((S + 2320#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗ ((S + 2360#64) ↦₃₂ 0xF000#32)) ∗ (ConLecheX86.F2.Prove.F9.FlushInst.HotRest S 192#64 200#64 208#64 224#64 img.tlam ∗ ((S + 2328#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.n - 1)) ∗
      ((S + 2336#64) ↦₆₄ BitVec.ofNat 64 img.tlam.n)) ∗
    (ConLecheX86.F2.Prove.F9.FlushInst.HotRest S 256#64 264#64 272#64 288#64 img.tpi ∗ ((S + 2344#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.n - 1)) ∗
      ((S + 2352#64) ↦₆₄ BitVec.ofNat 64 img.tpi.n))

theorem store_split (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = (((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗
      ((S + 152#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.limit - img.tapp.count)) ∗
      ((S + 216#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.limit - img.tlam.count)) ∗
      ((S + 280#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.limit - img.tpi.count)) ∗ StoreRest B S img) := by
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, StoreRest, ConLecheX86.Prove.Store.HotCellsApp2, ConLecheX86.F2.Prove.F9.FlushInst.HotRest]
  ac_rfl

/-! ## 2. The six cap words in the outer part's cells -/

section
variable [X86WP.XHost]

attribute [local irreducible] ConLecheX86.Model.knotHF2 in
/-- **The cap words the boundary test reads, in the outer part's cells**: the small flag, the scratch mark and
the four tables' flush marks, and the rest of the outer cells. The outer part for the cap words gives it. -/
structure CapCells {L2 : Lim2} (O : Outer L2) where
  small : O.O → BitVec 64
  smark : O.O → BitVec 64
  mapp : O.O → BitVec 64
  mlam : O.O → BitVec 64
  mpi : O.O → BitVec 64
  mgen : O.O → BitVec 64
  rest : BitVec 64 → BitVec 64 → St L2 → O.O → SepProp
  cells_eq : ∀ S B σ o, O.cells S B σ o =
    ((((S + 2184#64) ↦₆₄ small o) ∗ ((S + 2056#64) ↦₆₄ smark o) ∗ ((S + 2064#64) ↦₆₄ mapp o) ∗
      ((S + 2072#64) ↦₆₄ mlam o) ∗ ((S + 2080#64) ↦₆₄ mpi o) ∗ ((S + 2088#64) ↦₆₄ mgen o)) ∗ rest S B σ o)
  /-- The outer part's growth keeps the small flag (no declaration step writes `S_SMALL`). -/
  small_grows : ∀ σ o σ' o', O.grows σ o σ' o' → small o' = small o

variable {L2 : Lim2} {O : Outer L2} (K : CapCells O)

/-- **The eleven words of a laid-out state**: five from the store's image (T_APP's, T_LAM's and T_PI's are the
room left), six from the cap words. -/
def bndW (_S _B : BitVec 64) (_σ : St L2) (g : DG O) : BndW where
  small := K.small g.o
  atop := BitVec.ofNat 64 g.w.img.top
  smark := K.smark g.o
  capp := BitVec.ofNat 64 (g.w.img.tapp.limit - g.w.img.tapp.count)
  mapp := K.mapp g.o
  clam := BitVec.ofNat 64 (g.w.img.tlam.limit - g.w.img.tlam.count)
  mlam := K.mlam g.o
  cpi := BitVec.ofNat 64 (g.w.img.tpi.limit - g.w.img.tpi.count)
  mpi := K.mpi g.o
  cgen := BitVec.ofNat 64 g.w.tv.gen.count
  mgen := K.mgen g.o

variable (M : LMap)

/-- **The view without the eleven words.** -/
def VBW (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ StoreRest B S g.w.img ∗ (BvarCells S g.w.tv.bv ∗ GenRest S g.w.tv.gen) ∗
    EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ K.rest S B σ g.o ∗
    ⌜F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝

/-- **The split**: the whole-state view is the eleven words and the rest. -/
theorem v_bndW (S B : BitVec 64) (σ : St L2) (g : DG O) :
    F2.Prove.F9.IfaceWholeM.VW O M S B σ g = (BndCells S (bndW K S B σ g) ∗ VBW K M S B σ g) := by
  have ht : wT.cells S g.w.tv = (BvarCells S g.w.tv.bv ∗ GenCells S g.w.tv.gen) := rfl
  simp only [F2.Prove.F9.IfaceWholeM.VW, F2.Prove.F9.IfaceWholeM.VRW,
    F2.Prove.F9.IfaceWholeM.RestW, ht, store_split, gen_split, K.cells_eq, BndCells, bndW, VBW]
  ac_rfl

end

/-! ## 3. The view part of `flushW` -/

section
variable [X86WP.XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The view part at the per-map whole view**, from the cap words' cells. -/
def bndSplitW (K : CapCells O) : BndSplit (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) where
  bnd := bndW K
  VB := VBW K M
  v_bnd S B σ g := v_bndW K M S B σ g
  small_grows _ _ _ _ _ _ hg := K.small_grows _ _ _ _ (growsW_o hg)

end

end ConLecheX86.F2.Prove.F9.FlushInst
