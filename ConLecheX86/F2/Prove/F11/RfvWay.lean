import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.Walk.CallHeW
import X86WP.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.F2.Prove.F11.Replace (Left)

namespace ConLecheX86.F2.Prove.F11.Rfv

variable [XHost]

theorem RBack.up {V : Tables2} {α β : Type} {run' : RA V → MachineData → Store → Option (α × Store)} {run : RA V → MachineData → Store → Option (β × Store)} {d dd : Nat} {x y : RA V} {R F : SepProp}
    {t s : MachineData} {m : Mem 64} {ra ra' : Int64} {st : MachineState} (h : RBack run' d y F ra' (callEntry { s with dmem := m } ra') st)
    (hF : y.F = x.F) (hlim : y.lim = x.lim) (hnum : y.nst.num = x.nst.num) (hmark : y.nst.wk.mark = x.nst.wk.mark) (hgrow : Grow2 x.img y.img)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hbx : s.regs.rbx = t.regs.rbx) (hk : Kept t s)
    (hrun : ∀ st', Left (run' y (callEntry { s with dmem := m } ra')) y.st st' → Left (run x t) x.st st')
    (hup : memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ F) ⊢
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ R)) : RBack run dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.trans h14, h3.trans h15, h4, ⟨h5.1.trans hk.1, h5.2.1.trans hk.2.1, h5.2.2.1.trans hk.2.2.1, h5.2.2.2.trans hk.2.2.2⟩, ?_⟩
  have e14 : (callEntry { s with dmem := m } ra').regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [← h14]; rfl
  have e15 : (callEntry { s with dmem := m } ra').regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [← h15]; rfl
  have ebx : (callEntry { s with dmem := m } ra').regs.rbx.toBitVec = t.regs.rbx.toBitVec := by rw [← hbx]; rfl
  have ersp : (callEntry { s with dmem := m } ra').regs.rsp.toBitVec = s.regs.get64 .rsp - 8 := callEntry_rsp _ _
  rw [e14, e15, ebx, ersp] at h6
  have hC : LeftCells (run' y (callEntry { s with dmem := m } ra')) t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec y ⊢
      LeftCells (run x t) t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x := by
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun c' => pure_elim fun hφ => ?_
    obtain ⟨hl, a1, a2, a3, a4, a5, a6⟩ := hφ
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right c' (Entails.pure_right ⟨hrun st' hl, a1, a2, a3, hgrow.trans a4, ?_, a6.trans hmark⟩ ?_))))
    · rw [← hF, ← hnum]; exact a5
    · simp only [RCells, NWalk]; rw [hlim, hF]; exact entails_refl _
  refine Satisfies.mono ?_ h6
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left hC))) ?_
  generalize LeftCells (run x t) t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x = N
  refine entails_trans (Q := N ∗ (memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ F))) (Entails.of_eq ?_) ?_
  · show memRegion (s.regs.get64 .rsp - 8) 8 ∗ _ = _
    generalize memRegion (s.regs.get64 .rsp - 8) 8 = A
    generalize memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d = B
    ac_rfl
  refine entails_trans (sepConj_mono_right hup) ?_
  exact Entails.of_eq (by ac_rfl)

theorem RBack.tail {V : Tables2} {α : Type} {run : RA V → MachineData → Store → Option (α × Store)} {dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState} (h : RBack run dd x R ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hbx : s.regs.rbx = t.regs.rbx) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hk : Kept t s) (hrun : run x s = run x t) : RBack run dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [hsp, hbx, h14, h15, hrun] at h6
  exact ⟨h1, h2.trans h14, h3.trans h15, h4, ⟨h5.1.trans hk.1, h5.2.1.trans hk.2.1, h5.2.2.1.trans hk.2.2.1, h5.2.2.2.trans hk.2.2.2⟩, h6⟩

theorem RBack.drop {V : Tables2} {α : Type} {run : RA V → MachineData → Store → Option (α × Store)} {dd : Nat} {x : RA V} {J R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : RBack run dd x (J ∗ R) ra t st) : RBack run dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [← sepConj_assoc, ← sepConj_assoc] at h6 ⊢
  exact Satisfies.drop_mid h6

theorem RBack.exit {V : Tables2} {α : Type} {run : RA V → MachineData → Store → Option (α × Store)} {dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t s : MachineData} {st' : Store} {img' : StoreImg2}
    {vi' : V.Img} {c' : NumSt} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s) (hl : Left (run x t) x.st st') (ha : RAfter t.regs.r14.toBitVec x st' img' vi' c')
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' c' ∗ R))) : RBack run dd x R ra t ⟨s, Kraken.Labels.label! "wk_own_full"⟩ :=
  ⟨rfl, h14, h15, hdf, hk, Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right c' (Entails.pure_right ⟨hl, ha⟩ (entails_refl _))))))))) hm⟩

end ConLecheX86.F2.Prove.F11.Rfv
