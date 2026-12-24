import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Compose.Bridge.KeptNum
import ConLecheX86.F2.Compose.Bridge.KeptDoor
import ConLecheX86.F2.Compose.Bridge.TwoWaysK
import ConLecheX86.F2.Prove.Walk.DoorLend
import ConLecheX86.F2.Prove.F11.G0.FvarRangeGo
import ConLecheX86.F2.Prove.F11.G0.FvarRangeC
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
open ConLecheX86.Compose.Bridge.WalkFuelK (ent_of_eq)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK)
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf numOK setNum othersD cells_numOfD cells_setNumD keptOK_setNum geom_setNum numAcc_of acc_setNum)
open ConLecheX86.F2.Compose.Bridge.TwoWaysK (LaterK rmC_again)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again)
open ConLecheX86.F2.Prove.F11.G0.FvarRange (FvarDoor)

namespace ConLecheX86.F2.Compose.Bridge.FvarRangeKM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

private def storeRestF (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

section Knot

variable (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call (model state the knot's `RState`), at the map's view. -/
def argsOfM (y : KArgs (F2.Prove.View.WholeM.wholeKView M L) E1) : ConLecheX86.F2.Prove.F11.G0.FArgs RState :=
  ⟨y.σ, y.x.img, y.lim, numOf y.x.kept, y.lo⟩

/-- What the native does not touch, at the map's view. -/
def frameOfM (y : KArgs (F2.Prove.View.WholeM.wholeKView M L) E1) : SepProp :=
  storeRestF y.S y.x.img ∗ wT.cells y.S y.x.tv ∗ wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    othersD M y.S y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

def imgOfM (y : KArgs (F2.Prove.View.WholeM.wholeKView M L) E1) (c' : NumSt) (h : NumOK c') : KImg (F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨y.x.img, y.x.tv, y.x.env, setNum y.x.kept c' h, y.x.hs⟩

end Knot

set_option maxHeartbeats 1600000 in
theorem fvarRangeK_of_fvarRangeCM (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    {entry : Int64} (hnd : 112 ≤ nd)
    (h : MeetsW (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I) (@FvarDoor _ RState T.I) 0 entry) :
    MeetsW (ConLecheX86.F2.Prove.F11.fvarRangeK T nd) (Again (ConLecheX86.F2.Prove.F11.fvarRangeK T nd) 0 LaterK (Kraken.Labels.label! "ib_fvar_range_b")) 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine h.refine_res ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, hφ', hslack, hneed⟩ := hargs
  obtain ⟨hka, hxa, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 331776 ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hmod : t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = y.a.e := by
    rw [show t.noMem.regs.rdi.toBitVec.toNat = y.a.e from hdi]; exact Nat.mod_eq_of_lt h32
  have hkrep : ∀ c' hno, KRep (F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfM M L y c' hno) y.σ := fun c' hno =>
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_setNum hrep.2.2.2.2 c' hno⟩
  have hgeom : ∀ c' hno, KGeom (F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfM M L y c' hno) := fun c' hno =>
    ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl, geom_setNum _ _ _⟩
  refine ⟨argsOfM M L y, frameOfM M L y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h, ?_⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.fvarRangeK, rmC, ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM, frameOfM, storeRestF, KCells,
      StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, KDoorCells, KWalkCells,
      F2.Prove.View.WholeM.wholeKView, cells_numOfD, h14', h15', wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl
  ·
    refine ⟨?_, ?_, numOK y.x.kept, ?_, ?_⟩
    · show ConLecheX86.F2.Prove.F11.G0.ArenaR (I.store y.σ) y.x.img
      rw [hstI]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((I.store y.σ).viewE? (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [hstI, hmod]; exact hlive
    · show y.lo.toNat + 112 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      lia
  ·
    refine ⟨?_, ?_, ?_, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show WrOK t.noMem.regs.r14.toBitVec 4096
      rw [h14]; first | exact hka.1.1 | exact hka.1.1.within (by simp)
    · show ConLecheX86.F2.Prove.Walk.Wn.NumAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact numAcc_of hka.2.2.2.2
  ·
    intro s hres
    obtain ⟨r, hr, hrax⟩ := hres
    change @fvarB RState I coreWalkFuel (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32) y.σ = .ok (r, y.σ) at hr
    rw [hmod] at hr
    simp only [ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hP => ?_
    have hno : NumOK c' := hP
    refine Entails.sepExists_right r (Entails.sepExists_right y.σ
      (Entails.sepExists_right (imgOfM M L y c' hno) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hr, hrax, hkrep c' hno, hgeom c' hno, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    simp only [KCells, StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, KDoorCells, KWalkCells,
      F2.Prove.View.WholeM.wholeKView, imgOfM, cells_setNumD, frameOfM,
      storeRestF, h14', h15', wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl
  ·
    intro ra st hx
    refine Again.refine hx fun x' s hup hsp hsv _ _ => ?_
    obtain ⟨⟨c', hno, rfl⟩, hdi'⟩ := hup
    have h14s : s.regs.r14.toBitVec = y.S := by rw [hsv.2.2.2.2.1]; exact h14
    have h15s : s.regs.r15.toBitVec = y.B := by rw [hsv.2.2.2.2.2]; exact h15
    have hdis : s.regs.rdi.toBitVec.toNat = y.a.e := by
      rw [hdi', BitVec.toNat_ofNat]
      show t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 = _
      rw [hmod]; exact Nat.mod_eq_of_lt (by lia)
    refine ⟨{ y with x := imgOfM M L y c' hno }, ⟨_, hgeom c' hno, rfl, rfl⟩, ?_,
      ⟨h14s, h15s, ⟨hdis, hlive⟩, hkrep c' hno, hφ, hφ', hslack, by show y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; exact hneed⟩,
      ⟨⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, acc_setNum hka.2.2.2.2 c' hno⟩, hxa, by show StackArea y.lo s.regs.rsp.toBitVec; rw [hsp]; exact harea⟩⟩
    simp only [ConLecheX86.F2.Prove.F11.fvarRangeK, rmC, ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM, imgOfM, frameOfM, storeRestF, KCells,
      StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, KDoorCells, KWalkCells,
      F2.Prove.View.WholeM.wholeKView, cells_setNumD, MachineData.noMem, h14s, h15s, wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl

theorem fvarRangeK_wholeM (M : LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 112 ≤ nd)
    {entry : Int64} (h : MeetsW (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I) (@FvarDoor _ RState T.I) 0 entry)
    (hB : (ConLecheX86.F2.Prove.F11.fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range_b")) : (ConLecheX86.F2.Prove.F11.fvarRangeK T nd).Meets 0 entry :=
  rmC_again (fvarRangeK_of_fvarRangeCM M L T hV hnd h) hB

end ConLecheX86.F2.Compose.Bridge.FvarRangeKM
