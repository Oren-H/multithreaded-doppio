import ConLecheX86.F2.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.KeptNum
import ConLecheX86.F2.Compose.Bridge.KeptBoth
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.F11.DepthTwo
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf numOK numAcc_of)
open ConLecheX86.F2.Compose.Bridge.KeptBoth (setBoth othersB cells_both cells_setBoth keptOK_setBoth geom_setBoth)
open ConLecheX86.F2.Compose.Bridge.RfvKM (kept_walkLenM kept_stampsM)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK)
open ConLecheX86.F2.Compose.Bridge.WalkFuelK (meets_refine_res ent_of_eq storeRest walkFuel_T)

namespace ConLecheX86.F2.Compose.Bridge.WalkFuelKM

variable [XHost]

section Knot

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call, at the map's view. -/
def argsOfM (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) E1) :
    ConLecheX86.F2.Prove.F11.TWalk :=
  ⟨⟨y.σ.store, y.x.img.us, y.lim, numOf y.x.kept, y.lo⟩, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk⟩

def frameOfM (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) E1) : SepProp :=
  storeRest y.S y.x.img ∗ ConLecheX86.F2.Prove.View.wT.cells y.S y.x.tv ∗
    ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    othersB M y.S y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

def imgOfM (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) E1)
    (c' : NumSt) (h : NumOK c') (g : BitVec 32) (ws : List (BitVec 64)) :
    ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨y.x.img, y.x.tv, y.x.env, setBoth y.x.kept c' h g ws, y.x.hs⟩

end Knot

set_option maxHeartbeats 1600000 in
theorem walkFuelK_of_walkFuelCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    {entry : Int64} (hnd : 96 ≤ nd)
    (h : ConLecheX86.F2.Prove.F11.DepthGo.walkFuelC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.walkFuelK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hwf2 : y.σ.store.WF2 := hrep.1.wf2
  have hnum : NumOK (numOf y.x.kept) := numOK y.x.kept
  have hwl : y.x.kept.walk.length = aWords := kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := kept_stampsM hrep.2.2.2.2
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 331776 ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨argsOfM M L y, frameOfM M L y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.walkFuelK, ConLecheX86.F2.Prove.F7.rmC,
      ConLecheX86.F2.Prove.F11.DepthGo.walkFuelC, argsOfM, frameOfM, storeRest, ConLecheX86.F2.Prove.F7.KCells,
      StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.F2.Prove.F11.TWalkCells, ConLecheX86.F2.Prove.F11.KDoorCells, ConLecheX86.F2.Prove.F11.KWalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, cells_both, h14', h15', ConLecheX86.F2.Prove.View.wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl
  ·
    refine ⟨hwf2, hrep.1.arena, ?_, ?_, ⟨⟨hnum, ?_⟩, hwl, hst, ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L _ _ _ hrep⟩, ?_⟩
    · show t.noMem.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlive
    · show (y.σ.store.viewE? t.noMem.regs.rdi.toBitVec.toNat).isSome
      rw [hdi]; exact hlive
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      lia
    · show y.lo.toNat + 96 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨⟨?_, ?_, ?_, harea⟩, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show WrOK t.noMem.regs.r14.toBitVec 4096
      rw [h14]; exact hka.1.1
    · show ConLecheX86.F2.Prove.Walk.Wn.NumAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact numAcc_of hka.2.2.2.2
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s hres
    change s.regs.rax.toBitVec.toNat = depthP y.σ.store t.noMem.regs.rdi.toBitVec.toNat + fuelSlack at hres
    rw [hdi] at hres
    simp only [ConLecheX86.F2.Prove.F11.DepthGo.walkFuelC, ConLecheX86.F2.Prove.F11.DepthGo.TTopPost, argsOfM]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun q => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hc0, hl', hs'⟩ := hP
    have hc' : ConLecheX86.F2.Prove.Walk.Wn.NumOK q.1 := hc0
    have hm : @whnfWalkFuel RState I y.a.e y.σ = .ok (depthP y.σ.store y.a.e + fuelSlack, y.σ) :=
      walkFuel_T ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hwf hlive
        (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlive)
    have hkrep : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe
        (imgOfM M L y q.1 hc' q.2.1 q.2.2) y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_setBoth hrep.2.2.2.2 q.1 hc' hl' hs'⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x
        (imgOfM M L y q.1 hc' q.2.1 q.2.2) :=
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        geom_setBoth y.x.kept q.1 hc' q.2.1 (hl'.trans hwl.symm)⟩
    refine Entails.sepExists_right (depthP y.σ.store y.a.e + fuelSlack) (Entails.sepExists_right y.σ
      (Entails.sepExists_right (imgOfM M L y q.1 hc' q.2.1 q.2.2) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, hres, hkrep, hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.F11.TWalkCells, ConLecheX86.F2.Prove.F11.KDoorCells, ConLecheX86.F2.Prove.F11.KWalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfM,
      cells_setBoth, frameOfM,
      storeRest, h14', h15', ConLecheX86.F2.Prove.View.wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl

theorem ib_walk_fuel_meetsKM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 96 ≤ nd)
    {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.WalkFuelCode.codeAll k)
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 (Kraken.Labels.label! "ib_depth_b")) :
    (ConLecheX86.F2.Prove.F11.walkFuelK T nd).Meets 0 (Kraken.Labels.label! "ib_walk_fuel") :=
  walkFuelK_of_walkFuelCM M L T hV hnd (ConLecheX86.F2.Prove.F11.DepthGo.walkFuel_all hk look hclr hold)

theorem ib_walk_fuel_meetsK_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 96 ≤ nd)
    {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.WalkFuelCode.codeAll k)
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 (Kraken.Labels.label! "ib_depth_b")) :
    (ConLecheX86.F2.Prove.F11.walkFuelK T nd).Meets 0 (Kraken.Labels.label! "ib_walk_fuel") :=
  ib_walk_fuel_meetsKM M L T hV hnd hk look hclr hold

end ConLecheX86.F2.Compose.Bridge.WalkFuelKM
