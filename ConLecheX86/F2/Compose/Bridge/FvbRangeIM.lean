import ConLecheX86.F2.Prove.F11.G0.FvbRangeC
import ConLecheX86.F2.Compose.Bridge.KeptNum
import ConLecheX86.F2.Compose.Bridge.RfvIC
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.MentAnyIM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

namespace ConLecheX86.F2.Compose.Bridge.FvbRangeIM

section Fvar

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Compose.Bridge.WalkFuelK (meets_refine_res ent_of_eq)
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

section Ib

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (I_eq : I = ConLecheX86.F2.Prove.F11.indCtxK K IndCtx.checkConstantVal false)
  (cn : ∀ (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)), (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x).NoRO)

/-- The tier at the whole view. -/
abbrev tierWFM : ConLecheX86.F2.Prove.F11.TierI := ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩

/-- The native's ghost at an F11 call (model state the knot's `RState`). -/
def argsOfM (y : IArgs (tierWFM M L K I I_eq cn) E1) : ConLecheX86.F2.Prove.F11.G0.FbArgs RState :=
  ⟨y.σ, y.x.img, y.lim, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk, y.lo⟩

/-- What the native does not touch: the knot's frame (tower `false`) and the W_IB room. -/
def frameOfM (y : IArgs (tierWFM M L K I I_eq cn) E1) : SepProp :=
  ConLecheX86.F2.Compose.Bridge.WalkFuelK.storeRest y.S y.x.img ∗ wT.cells y.S y.x.tv ∗ wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false ∗
    IbRoom y.S y.rb y.rt y.rl

/-- The new image: the walk memo's generation and area replaced. -/
def imgOfM (y : IArgs (tierWFM M L K I I_eq cn) E1) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨y.x.img, y.x.tv, y.x.env, ConLecheX86.F2.Compose.Bridge.RfvK.keptOf y.x.kept gen' ws', y.x.hs⟩

end Ib

set_option maxHeartbeats 1600000 in
theorem fvarRangeIC_of_fvarRangeCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    {entry : Int64} (hnd : 16 ≤ nd)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (h : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeBC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, _, hslack, hneed, hroom⟩ := hargs
  obtain ⟨hka, _, _, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hwl : y.x.kept.walk.length = aWords := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM hrep.2.2.2.2
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 331776 ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hmod : t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = y.a.e := by
    rw [show t.noMem.regs.rdi.toBitVec.toNat = y.a.e from hdi]; exact Nat.mod_eq_of_lt h32
  refine ⟨argsOfM M L K I I_eq cn y, frameOfM M L K I I_eq cn y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.G4.fvarRangeIC, ConLecheX86.F2.Prove.F11.ibC, ConLecheX86.F2.Prove.F11.G0.fvarRangeBC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM, frameOfM, ConLecheX86.F2.Compose.Bridge.WalkFuelK.storeRest, KCells,
      StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.WholeM.keptRestW, h14', h15', wT]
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
      lia
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      lia
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by lia))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by lia)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by lia))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s hres
    obtain ⟨r, hr, hrax⟩ := hres
    change @fvarB RState I coreWalkFuel (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32) y.σ = .ok (r, y.σ) at hr
    rw [hmod] at hr
    simp only [ConLecheX86.F2.Prove.F11.G0.fvarRangeBC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hl', hs'⟩ := hP
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfM M L K I I_eq cn y gen' ws') y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM hrep.2.2.2.2 hl' hs'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfM M L K I I_eq cn y gen' ws') :=
      ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    have hacc' : KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B (imgOfM M L K I I_eq cn y gen' ws') :=
      ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, ConLecheX86.F2.Compose.Bridge.MentAnyIM.keptAcc_keptOfM (M := M) (S := y.S) (B := y.B) hka.2.2.2.2 (hl'.trans hwl.symm)⟩
    refine Entails.sepExists_right r (Entails.sepExists_right y.σ
      (Entails.sepExists_right (imgOfM M L K I I_eq cn y gen' ws') (Entails.sepExists_right y.φ
        (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hr, hrax, hkrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom _ hgeom, hacc', Store.Ext.refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩)
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [KCells, StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfM, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
      ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Compose.Bridge.RfvK.keptOf, frameOfM,
      ConLecheX86.F2.Compose.Bridge.WalkFuelK.storeRest, h14', h15', wT]
    refine ent_of_eq ?_
    try simp only [emp_sepConj, sepConj_emp]
    ac_rfl

theorem fvarRangeIC_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 16 ≤ nd)
    {entry : Int64} (h : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeBC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 entry :=
  fvarRangeIC_of_fvarRangeCM M L T hV hnd (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) h

end Fvar

end ConLecheX86.F2.Compose.Bridge.FvbRangeIM
