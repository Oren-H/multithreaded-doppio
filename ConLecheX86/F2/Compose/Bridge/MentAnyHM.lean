import ConLecheX86.F2.Compose.Bridge.KeptDoor
import ConLecheX86.F2.Compose.Bridge.TwoWaysK
import ConLecheX86.F2.Compose.Bridge.KeptNum
import ConLecheX86.F2.Compose.Bridge.MentAnyH
import ConLecheX86.F2.Compose.Bridge.MentAnyIM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.MentionsGo (mentAnyC MAArgs)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf numOK setNum othersD cells_numOfD cells_setNumD keptOK_setNum geom_setNum numAcc_of)
open ConLecheX86.Prove.F11.MentionsGo (names bw)
open ConLecheX86.F2.Compose.Bridge.MentAnyK (bw_toNat lent_met ownM qM qM')
open ConLecheX86.F2.Prove.F11.MentionsAny (AnyDoor)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again)
open ConLecheX86.F2.Compose.Bridge.TwoWaysK (LaterI ibWC_again)
open ConLecheX86.F2.Compose.Bridge.MentAnyH (names_one)

namespace ConLecheX86.F2.Compose.Bridge.MentAnyHM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

theorem mentionsAnyHIC_of_mentAnyCM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    (hnd : 80 ≤ nd)
    {entry : Int64} (h : MeetsW mentAnyC AnyDoor 0 entry) :
    MeetsW (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nd) (Again (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nd) 0 LaterI (Kraken.Labels.label! "ib_mentions_any_b")) 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine (lent_met h).resPost.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ, hslack, hneed, hroom⟩, hn⟩ := hargs
  obtain ⟨hka, hra, hxa, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.S + 8288#64 := by
    have e : t.regs.rdi.toBitVec = t.regs.r14.toBitVec + 8288#64 := hdi
    rw [e, h14']
  have hhs : 24 < y.x.hs.length := by
    have := hsLen_of_hOKW (fe := y.fe) (st := y.σ.store) (hs := y.x.hs) hrep.2.2.2.1
    lia
  have hcell := ConLecheX86.Prove.Store.words32_cell (y.S + 8192#64) y.x.hs 24 hhs
  rw [show y.S + 8192#64 + BitVec.ofNat 64 (4 * 24) = y.S + 8288#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hcell
  have hrd24 : RdOK (y.S + 8288#64) 4 := by
    have := hka.2.2.2.1.sub 96 4 (by lia)
    rwa [show y.S + 8192#64 + BitVec.ofNat 64 96 = y.S + 8288#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hR0 := cells_numOfD M y.S y.B y.x.kept
  have hR := cells_setNumD M y.S y.B y.x.kept
  generalize othersD M y.S y.x.kept = Rk at hR0 hR
  have hkrep : ∀ c' hno, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (⟨y.x.img, y.x.tv, y.x.env, setNum y.x.kept c' hno, y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) y.σ := fun c' hno =>
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_setNum hrep.2.2.2.2 c' hno⟩
  have hgeom : ∀ c' hno, KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (⟨y.x.img, y.x.tv, y.x.env, setNum y.x.kept c' hno, y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) := fun c' hno =>
    ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).tGeom_refl _, rfl, rfl, geom_setNum _ _ _⟩
  have hacc' : ∀ c' hno, KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B (⟨y.x.img, y.x.tv, y.x.env, setNum y.x.kept c' hno, y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) := fun c' hno =>
    ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, hka.2.2.2.2⟩
  refine ⟨⟨⟨y.σ.store, y.x.img.us, y.lim, numOf y.x.kept, y.lo⟩,
      [y.x.hs.getD 24 0#32]⟩,
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.x.img.limit - 3)) ∗
      HotCellsApp2 y.S y.x.img.tapp ∗
      HotCellsLam2 y.S y.x.img.tlam ∗
      HotCellsPi2 y.S y.x.img.tpi) ∗
      ConLecheX86.F2.Prove.View.wT.cells y.S y.x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) (y.x.hs.take 24) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8288#64 + 4#64) (y.x.hs.drop (24 + 1)) ∗ Rk ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false ∗
      IbRoom y.S y.rb y.rt y.rl,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h, ?_⟩
  ·
    simp only [ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC, ConLecheX86.F2.Prove.F11.ibWC, lendC, ownM, IbList,
      X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, qM, ConLecheX86.F2.Prove.F7.KCells,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, KDoorCells, KWalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR0, StoreCells2, hcell, h14', h15', hdi', sepConj_emp,
      emp_sepConj]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  ·
    refine ⟨hwf, hrep.1.arena, ?_, ?_, ⟨numOK y.x.kept, ?_⟩, ?_, ?_, ?_⟩
    · show t.noMem.regs.rdx.toBitVec.toNat < 2 ^ 32
      rw [hdx]; exact h32
    · show (y.σ.store.viewE? t.noMem.regs.rdx.toBitVec.toNat).isSome
      rw [hdx]; exact hlive
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      unfold cStackSlack at hslack; lia
    · show t.noMem.regs.rsi.toBitVec = BitVec.ofNat 64 [y.x.hs.getD 24 0#32].length
      apply BitVec.eq_of_toNat_eq
      rw [hsi]; rfl
    · show 1 < 2 ^ 60
      decide
    · show y.lo.toNat + 80 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨⟨?_, ?_, ?_, harea⟩, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show WrOK t.noMem.regs.r14.toBitVec 4096
      rw [h14]; first | exact hka.1.1 | exact hka.1.1.within (by simp)
    · show ConLecheX86.F2.Prove.Walk.Wn.NumAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact numAcc_of hka.2.2.2.2
    · show RdOK t.noMem.regs.rdi.toBitVec (4 * [y.x.hs.getD 24 0#32].length)
      rw [hdi']; exact hrd24
  ·
    intro s
    simp only [lendC, qM']
    rw [sepConj_assoc]
    refine Entails.pure_left fun hres => ?_
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun c' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    have hno : ConLecheX86.F2.Prove.Walk.Wn.NumOK c' := hP
    have hwfI : (I.store y.σ).WF := by rw [hstI]; exact hwf.toWF
    have heI : ((I.store y.σ).viewE? y.a.e).isSome := by rw [hstI]; exact hlive
    have hm : @mentionsAnyConst RState I [y.a.n] y.a.e y.σ = .ok (mentP y.σ.store [y.a.n] y.a.e, y.σ) := by
      have := @mentionsAnyConst_run RState I y.σ hwfI [y.a.n] y.a.e heI h32
      rw [hstI] at this
      exact this
    have hres' : resB (mentP y.σ.store [y.a.n] y.a.e) y.σ s := by
      have hr : s.regs.rax.toBitVec =
          bw (mentP y.σ.store (names [y.x.hs.getD 24 0#32]) t.regs.rdx.toBitVec.toNat) := hres
      show s.regs.rax.toBitVec.toNat = _
      rw [hr, names_one, ← hn, show t.regs.rdx.toBitVec.toNat = y.a.e from hdx, bw_toNat]
    refine Entails.sepExists_right (mentP y.σ.store [y.a.n] y.a.e) (Entails.sepExists_right y.σ
      (Entails.sepExists_right (⟨y.x.img, y.x.tv, y.x.env, setNum y.x.kept c' hno, y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, hres', hkrep c' hno, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom _ (hgeom c' hno), hacc' c' hno, Store.Ext.refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩)
    simp only [ownM, IbList, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, Nat.sub_self,
      memRegion_zero, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      KDoorCells, KWalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR, StoreCells2, hcell, h14', h15', hdi', sepConj_emp, emp_sepConj]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  ·
    intro ra st hx
    refine Again.refine hx fun x' s hup hsp hsv _ _ => ?_
    obtain ⟨⟨c', hno, rfl⟩, e1, e2, e3⟩ := hup
    have h14s : s.regs.r14.toBitVec = y.S := by rw [hsv.2.2.2.2.1]; exact h14
    have h15s : s.regs.r15.toBitVec = y.B := by rw [hsv.2.2.2.2.2]; exact h15
    have hdis : s.regs.rdi.toBitVec = y.S + 8288#64 := by rw [e1]; exact hdi'
    refine ⟨{ y with x := ⟨y.x.img, y.x.tv, y.x.env, setNum y.x.kept c' hno, y.x.hs⟩ }, ⟨_, hgeom c' hno, rfl, rfl⟩, ?_,
      ⟨⟨h14s, h15s, ⟨by show s.regs.rdi.toBitVec = s.regs.r14.toBitVec + 8288#64; rw [hdis, h14s], by show s.regs.rsi.toBitVec.toNat = _; rw [e2]; exact hsi,
          by show s.regs.rdx.toBitVec.toNat = _; rw [e3]; exact hdx, hlive⟩, hkrep c' hno, hφ, hslack, by show y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; exact hneed, hroom⟩, hn⟩,
      ⟨hacc' c' hno, hra, hxa, by show StackArea y.lo s.regs.rsp.toBitVec; rw [hsp]; exact harea⟩⟩
    simp only [ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC, ConLecheX86.F2.Prove.F11.ibWC, lendC, ownM, IbList, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, qM,
      ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, KDoorCells, KWalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR, StoreCells2, hcell,
      MachineData.noMem, h14s, h15s, hdis, sepConj_emp, emp_sepConj]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

theorem mentionsAnyHIC_wholeM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 80 ≤ nd) {entry : Int64} (h : MeetsW mentAnyC AnyDoor 0 entry)
    (hB : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any_b")) : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nd).Meets 0 entry :=
  ibWC_again (mentionsAnyHIC_of_mentAnyCM M L T hV hnd h) hB

end ConLecheX86.F2.Compose.Bridge.MentAnyHM
