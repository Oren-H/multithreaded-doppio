import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
  ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Compose.Bridge.WalkFuelK (meets_refine_res ent_of_eq)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.FvarRangeKM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

private def storeRestF (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

private def keptOfF (k : ConLecheX86.F2.Prove.View.KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    ConLecheX86.F2.Prove.View.KeptW :=
  { k with gen := gen', walk := ws' }

omit [XHost] in
private theorem keptOK_walkMF {M : LMap} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ)
    {g : BitVec 32} {ws : List (BitVec 64)} (hl : ws.length = aWords) (hs : StampsLe g ws) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (keptOfF k g ws) σ :=
  ⟨⟨h.1.krel, h.1.t89, h.1.t11, h.1.side, h.1.leqvVals, h.1.inst, hl, hs, h.1.lrel, h.1.lbound,
    h.1.lbvLen, h.1.lbvFit, h.1.lbvOK, h.1.geom⟩, { h.2 with }⟩

omit [XHost] in
private theorem kept_walkLenMF {M : LMap} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : k.walk.length = aWords :=
  h.1.walkLen

omit [XHost] in
private theorem kept_stampsMF {M : LMap} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : StampsLe k.gen k.walk :=
  h.1.stamps

section Knot

variable (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call (model state the knot's `RState`), at the map's view. -/
def argsOfM (y : KArgs (F2.Prove.View.WholeM.wholeKView M L) E1) : ConLecheX86.F2.Prove.F11.G0.FArgs RState :=
  ⟨y.σ, y.x.img, y.lim, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk, y.lo⟩

/-- What the native does not touch, at the map's view. -/
def frameOfM (y : KArgs (F2.Prove.View.WholeM.wholeKView M L) E1) : SepProp :=
  storeRestF y.S y.x.img ∗ wT.cells y.S y.x.tv ∗ wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The new image, at the map's view: the walk memo's generation and area replaced. -/
def imgOfM (y : KArgs (F2.Prove.View.WholeM.wholeKView M L) E1) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : KImg (F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨y.x.img, y.x.tv, y.x.env, keptOfF y.x.kept gen' ws', y.x.hs⟩

end Knot

set_option maxHeartbeats 1600000 in
theorem fvarRangeK_of_fvarRangeCM (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    {entry : Int64} (hnd : 16 ≤ nd)
    (hwfit : ∀ fe (x : KImg (F2.Prove.View.WholeM.wholeKView M L)) σ,
      KRep (F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (h : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.fvarRangeK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hwl : y.x.kept.walk.length = aWords := kept_walkLenMF hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := kept_stampsMF hrep.2.2.2.2
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 1048576 ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hmod : t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = y.a.e := by
    rw [show t.noMem.regs.rdi.toBitVec.toNat = y.a.e from hdi]; exact Nat.mod_eq_of_lt h32
  refine ⟨argsOfM M L y, frameOfM M L y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.fvarRangeK, rmC, ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM, frameOfM, storeRestF, KCells,
      StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      F2.Prove.View.WholeM.wholeKView,
      F2.Prove.View.WholeM.keptCellsW, F2.Prove.View.WholeM.keptRestW, h14', h15', wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl
  ·
    refine ⟨?_, ?_, hwl, hst, hwfit _ _ _ hrep, ?_, ?_⟩
    · show ConLecheX86.F2.Prove.F11.G0.ArenaR (I.store y.σ) y.x.img
      rw [hstI]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((I.store y.σ).viewE? (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [hstI, hmod]; exact hlive
    · show y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      omega
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s hres
    obtain ⟨r, hr, hrax⟩ := hres
    change @fvarB RState I coreWalkFuel (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32) y.σ = .ok (r, y.σ) at hr
    rw [hmod] at hr
    simp only [ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hl', hs'⟩ := hP
    have hkrep : KRep (F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfM M L y gen' ws') y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_walkMF hrep.2.2.2.2 hl' hs'⟩
    have hgeom : KGeom (F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfM M L y gen' ws') :=
      ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    refine Entails.sepExists_right r (Entails.sepExists_right y.σ
      (Entails.sepExists_right (imgOfM M L y gen' ws') (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hr, hrax, hkrep, hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    simp only [KCells, StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      F2.Prove.View.WholeM.wholeKView, imgOfM,
      F2.Prove.View.WholeM.keptCellsW, F2.Prove.View.WholeM.keptRestW, keptOfF, frameOfM,
      storeRestF, h14', h15', wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl

theorem fvarRangeK_wholeM (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 16 ≤ nd)
    {entry : Int64} (h : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.fvarRangeK T nd).Meets 0 entry :=
  fvarRangeK_of_fvarRangeCM M L T hV hnd (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) h

end ConLecheX86.F2.Compose.Bridge.FvarRangeKM
