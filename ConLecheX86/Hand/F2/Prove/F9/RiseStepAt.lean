import ConLecheX86.Hand.F2.Prove.F9.StartStepAt
import ConLecheX86.Hand.F2.Prove.F9.RiseKeep
import ConLecheX86.Prove.Kept.ModelPair

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Hand.Kept

namespace ConLecheX86.F2.Prove.F9.FlushInst

open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.View.WholeM (keptCellsW keptOKW headW keptCellsW_head)
open ConLecheX86.F2.Prove.Kept.PairHome (HImg HCells hBound)
open ConLecheX86.Prove.Kept (riseH)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLawsR topW fvW)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (VW VRW RestW PureW InvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushR (RiseCells RiseStep)
open ConLecheX86.F2.Prove.Kept.MemoTable (tblNoHome tblAll_home)

/-- The kept part with the pairs' number one higher and their second home empty. -/
def riseK (k : KeptW) : KeptW := { k with mem := k.mem.setHome (riseH k.mem.fr.home) }

/-- The second home's cells without the two words. -/
def HomeRest (S : BitVec 64) (h : HImg) : SepProp := ((S + 3864#64) ↦₆₄ h.base) ∗ (h.base ↦₆₄* h.ws)

theorem home_split (S : BitVec 64) (h : HImg) : HCells S h = (RiseCells S (BitVec.ofNat 32 h.room) (BitVec.ofNat 32 h.num) ∗ HomeRest S h) := by
  simp only [HCells, RiseCells, HomeRest]
  ac_rfl

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2)

variable {M} in
/-- **The kept part behind a record**: the pairs' relation at the new number (`PairRel.riseP`), every other clause the old one. -/
theorem keptOKW_rise {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState} (h : keptOKW M L2 fe img k σ) (hov : fe.ovl = [])
    (hn : k.mem.fr.home.num < 2 ^ 31) : keptOKW M L2 fe img (riseK k) σ.riseP := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact
      { h1 with
        krel := ⟨{ h1.krel.t12 with }, h1.krel.x.congr rfl rfl, h1.krel.pair.riseP (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hn) (by decide))⟩
        t89 := { h1.t89 with }
        t11 := { h1.t11 with }
        side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
        lrel := h1.lrel.of_eq rfl rfl rfl
        hbound := by
          refine ⟨?_, h1.hbound.2⟩
          show k.mem.fr.home.num + 1 + fe.ovl.length ≤ _
          rw [hov]
          exact Nat.le_trans (show k.mem.fr.home.num + 1 + 0 ≤ FrHome.NUM_LIMIT from hn) (Nat.le_add_right _ _) }
  · exact { h2 with mem := ⟨h2.mem.1, ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.lsUp (σ := σ) (σ' := σ.riseP) h2.mem.2 (fun _ _ hu => hu) rfl ⟨rfl, rfl, rfl⟩⟩ }

/-- The state behind a record. -/
def riseSt (σ : St L2) : St L2 := { σ with core := σ.core.riseP }

/-- Its layout. -/
def riseLay (g : DG O) : DG O := { g with w := { g.w with kept := riseK g.w.kept } }

/-- The view without the two words. -/
def RiseRest (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  (((S + 1256#64) ↦₆₄ topW O S B g) ∗ ConLecheX86.Prove.Store.StoreCells2 B S g.w.img ∗ ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗
    ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    headW M S g.w.kept ∗ tblNoHome S g.w.kept.mem ∗ HomeRest S g.w.kept.mem.fr.home) ∗ RestW O M S B σ g

set_option maxRecDepth 4000 in
theorem vw_rise (S B : BitVec 64) (σ : St L2) (g : DG O) :
    VW O M S B σ g = (RiseCells S (BitVec.ofNat 32 g.w.kept.mem.fr.home.room) (BitVec.ofNat 32 g.w.kept.mem.fr.home.num) ∗ RiseRest M O S B σ g) := by
  simp only [VW, VRW, keptCellsW_head, tblAll_home, home_split, RiseRest]
  ac_rfl

variable {O} {M} in
/-- The number is the word's value. -/
theorem num_lt {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState} (h : keptOKW M L2 fe img k σ)
    (hn : (BitVec.ofNat 32 k.mem.fr.home.num).toNat < 2 ^ 31) : k.mem.fr.home.num < 2 ^ 31 := by
  have h1 := h.1.krel.pair.ok.rel.num_lt
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hn

variable {O} in
theorem pureW_rise {S B : BitVec 64} {σ : St L2} {g : DG O} (h : PureW O M S B σ g) (hn : (BitVec.ofNat 32 g.w.kept.mem.fr.home.num).toNat < 2 ^ 31) :
    PureW O M S B (riseSt σ) (riseLay O g) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ha, hr⟩ := h
  exact ⟨⟨h1, h2, h3, h4, keptOKW_rise h5 rfl (num_lt h5 hn)⟩, ha, hr⟩

/-- **The two words written**: the view behind a record. -/
theorem vw_rise_fill (hO : OuterWords O) (S B : BitVec 64) (σ : St L2) (g : DG O) (hn : (BitVec.ofNat 32 g.w.kept.mem.fr.home.num).toNat < 2 ^ 31) :
    RiseCells S (BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) (BitVec.ofNat 32 g.w.kept.mem.fr.home.num + 1#32) ∗ RiseRest M O S B σ g ⊢ VW O M S B (riseSt σ) (riseLay O g) := by
  rw [vw_rise, show BitVec.ofNat 32 g.w.kept.mem.fr.home.num + 1#32 = BitVec.ofNat 32 (g.w.kept.mem.fr.home.num + 1) from (BitVec.ofNat_add _ _).symm]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold RestW
  rw [show O.cells S B (riseSt σ) (riseLay O g).o = O.cells S B σ g.o from hO S B σ _ g.o rfl]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  exact fun h hh => ⟨hh.1, pureW_rise M hh.2 hn⟩

/-- The step writes words alone. -/
theorem riseWords (σ : St L2) (g : DG O) : WordsW σ g (riseSt σ) (riseLay O g) := ⟨σ.core.riseP, riseK g.w.kept, rfl, fun _ => RState.second_of_empty rfl, rfl, rfl⟩

/-- The boundary's invariant behind a record. -/
theorem invW_rise {σ : St L2} (h : ConLecheX86.F2.Prove.F9.ClCheckCap.InvW σ) : ConLecheX86.F2.Prove.F9.ClCheckCap.InvW (riseSt σ) := by
  obtain ⟨P, hB⟩ := h
  exact ⟨P, { hB with kok := hB.kok.riseP }⟩

variable (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The step behind a record at the flush interface `theFlushCMAt`.** -/
def riseAt (hO : OuterWords (theOuterCM F11 Front M Lw)) (DFA : DeclFacts2At M L2) : RiseStep (theFlushCMAt M F11 Front Lw L DFA) where
  room _ g := BitVec.ofNat 32 g.w.kept.mem.fr.home.room
  num _ g := BitVec.ofNat 32 g.w.kept.mem.fr.home.num
  rest S B σ g := RiseRest M (theOuterCM F11 Front M Lw) S B σ g
  split S B σ g := vw_rise M (theOuterCM F11 Front M Lw) S B σ g
  st σ _ := riseSt σ
  lay _ g := riseLay (theOuterCM F11 Front M Lw) g
  fill S B σ g _ hn := vw_rise_fill M (theOuterCM F11 Front M Lw) hO S B σ g hn
  fl σ g _ _ := ⟨.inr (riseWords (theOuterCM F11 Front M Lw) σ g), rfl, fun hI => ⟨invW_rise hI, rfl, rfl⟩⟩
  tiled σ g _ _ h := ⟨tiledB_words (capViewCM F11 Front M Lw) h (riseWords (theOuterCM F11 Front M Lw) σ g), RState.second_of_empty rfl⟩
  lo _ _ _ _ h := h
  small _ _ _ _ _ := rfl

end

end ConLecheX86.F2.Prove.F9.FlushInst
