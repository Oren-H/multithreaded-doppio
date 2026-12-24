import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open ConLecheX86.F2.Compose.Bridge.RfvK (walkW keptOf keptOf_wb keptOf_gen keptOf_walk)
open ConLecheX86.F2.Compose.Bridge.RfvKM (kept_splitM keptOK_walkM kept_walkLenM kept_stampsM)
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.NestOccKM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem nestOccRO_coreM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {α : Type}
    (nA : α → BitVec 64) (nm : α → List Handle) (wlo whi we : α → Nat)
    (regs : RState → α → MachineData → Prop)
    (hregs : ∀ σ a t, regs σ a t → t.regs.rdi.toBitVec = nA a ∧ t.regs.rsi.toBitVec.toNat = (nm a).length ∧
      t.regs.rdx.toBitVec.toNat = wlo a ∧ t.regs.rcx.toBitVec.toNat = whi a ∧ t.regs.r8.toBitVec.toNat = we a ∧
      LiveE σ.store (we a) ∧ (nm a).length < 2 ^ 60)
    (xacc : α → Prop) {nd : Nat} (hnd : 48 ≤ nd)
    (hwfit : ∀ fe (x : KImg (F2.Prove.View.WholeM.wholeKView M L)) σ,
      KRep (F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    {entry : Int64} (h : ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 entry) :
    (rmC T.V { regs := regs, res := resB, xcells := fun x => HsRO (nA x) (nm x), xacc := xacc, need := nd }
      (fun x _ _ => @nestOcc RState T.I (nm x) (wlo x) (whi x) (we x)) fuelTop).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine (ConLecheX86.F2.Compose.Bridge.LeafReadersB.meets_resPost h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hreg, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hlive, hlen⟩ := hregs _ _ _ hreg
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have hwf1 : y.σ.store.WF := hrep.1.wf
  have hwl : y.x.kept.walk.length = aWords := kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := kept_stampsM hrep.2.2.2.2
  have h32 : we y.a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
  have hr8' : (t.regs.r8.toBitVec.setWidth 32).toNat = we y.a := by
    rw [BitVec.toNat_setWidth, show t.regs.r8.toBitVec.toNat = we y.a from hr8, Nat.mod_eq_of_lt h32]
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  obtain ⟨Rk, hR⟩ := kept_splitM M y.S y.B y.x.kept
  have hR0 : F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (Rk ∗ walkW y.S y.x.kept) :=
    hR y.x.kept.gen y.x.kept.walk
  refine ⟨⟨⟨y.σ.store, y.x.img.us, y.lim, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk, y.lo⟩, nA y.a, nm y.a⟩,
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.x.img.limit - 3)) ∗
      HotCellsApp2 y.S y.x.img.tapp ∗
      HotCellsLam2 y.S y.x.img.tlam ∗
      HotCellsPi2 y.S y.x.img.tpi) ∗
      ConLecheX86.F2.Prove.View.wT.cells y.S y.x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ Rk ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    simp only [ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F11.nestOccK, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      F2.Prove.View.WholeM.wholeKView, hR0, walkW, StoreCells2, h14', h15']
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  ·
    refine ⟨hwf, hrep.1.arena, hdi, ?_, hlen, ?_, hwl, hst, ?_, ?_, hwfit _ _ _ hrep⟩
    · show t.noMem.regs.rsi.toBitVec = BitVec.ofNat 64 (nm y.a).length
      apply BitVec.eq_of_toNat_eq
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show (y.σ.store.viewE? (t.noMem.regs.r8.toBitVec.setWidth 32).toNat).isSome
      rw [hr8']; exact hlive
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      unfold cStackSlack at hslack; omega
    · show y.lo.toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s
    simp only [ConLecheX86.F2.Prove.F11.nestOccK]
    rw [sepConj_assoc]
    refine Entails.pure_left fun hres => ?_
    simp only [sepExists_sepConj]
    refine sepExists_elim fun gm => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hl', hs', _⟩ := hP
    have hwfI : (I.store y.σ).WF := by rw [hstI]; exact hwf1
    have heI : ((I.store y.σ).viewE? (we y.a)).isSome := by rw [hstI]; exact hlive
    have hm : @nestOcc RState I (nm y.a) (wlo y.a) (whi y.a) (we y.a) y.σ =
        .ok (noccP y.σ.store (nm y.a) (wlo y.a) (whi y.a) (we y.a), y.σ) := by
      have := @nestOcc_run RState I y.σ hwfI (nm y.a) (wlo y.a) (whi y.a) (we y.a) heI h32
      rw [hstI] at this
      exact this
    have hres' : resB (noccP y.σ.store (nm y.a) (wlo y.a) (whi y.a) (we y.a)) y.σ s := by
      have hr : s.regs.rax.toBitVec = if noccP y.σ.store (nm y.a) t.regs.rdx.toBitVec.toNat
          t.regs.rcx.toBitVec.toNat (t.regs.r8.toBitVec.setWidth 32).toNat then 1#64 else 0#64 := hres
      show s.regs.rax.toBitVec.toNat = _
      rw [hr, hr8', show t.regs.rdx.toBitVec.toNat = wlo y.a from hdx,
        show t.regs.rcx.toBitVec.toNat = whi y.a from hcx]
      cases noccP y.σ.store (nm y.a) (wlo y.a) (whi y.a) (we y.a) <;> rfl
    have hkrep : KRep (F2.Prove.View.WholeM.wholeKView M L) y.fe
        (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gm.1 gm.2, y.x.hs⟩ :
          KImg (F2.Prove.View.WholeM.wholeKView M L)) y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_walkM hrep.2.2.2.2 hl' hs'⟩
    have hgeom : KGeom (F2.Prove.View.WholeM.wholeKView M L) y.x
        (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gm.1 gm.2, y.x.hs⟩ :
          KImg (F2.Prove.View.WholeM.wholeKView M L)) :=
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        (F2.Prove.View.WholeM.wholeKView M L).tGeom_refl _, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    refine Entails.sepExists_right (noccP y.σ.store (nm y.a) (wlo y.a) (whi y.a) (we y.a))
      (Entails.sepExists_right y.σ
      (Entails.sepExists_right (⟨y.x.img, y.x.tv, y.x.env, keptOf y.x.kept gm.1 gm.2, y.x.hs⟩ :
        KImg (F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, hres', hkrep, hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      F2.Prove.View.WholeM.wholeKView, hR,
      keptOf_wb, keptOf_gen, keptOf_walk, walkW, StoreCells2, h14', h15']
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

theorem nestOccROK_of_nestOccKM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 48 ≤ nd)
    (hwfit : ∀ fe (x : KImg (F2.Prove.View.WholeM.wholeKView M L)) σ,
      KRep (F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    {entry : Int64} (h : ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 entry) : (ConLecheX86.F2.Prove.F11.nestOccROK T nd).Meets 0 entry :=
  nestOccRO_coreM M L T hV ConLecheX86.Prove.F11.NestOccRArgs.nA (fun x => IbList.hs x.vs)
    ConLecheX86.Prove.F11.NestOccRArgs.lo ConLecheX86.Prove.F11.NestOccRArgs.hi
    ConLecheX86.Prove.F11.NestOccRArgs.e ConLecheX86.Prove.F11.NestOccRArgs.regs
    (fun _ _ _ hr => ⟨hr.1, by rw [hr.2.1]; exact (List.length_map _).symm, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2.1, by rw [IbList.hs, List.length_map]; exact hr.2.2.2.2.2.2⟩)
    ConLecheX86.Prove.F11.NestOccRArgs.acc hnd hwfit h

theorem nestOccROK_of_nestOccKM_fit (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 48 ≤ nd)
    {entry : Int64} (h : ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 entry) : (ConLecheX86.F2.Prove.F11.nestOccROK T nd).Meets 0 entry :=
  nestOccROK_of_nestOccKM M L T hV hnd (F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) h

end ConLecheX86.F2.Compose.Bridge.NestOccKM
