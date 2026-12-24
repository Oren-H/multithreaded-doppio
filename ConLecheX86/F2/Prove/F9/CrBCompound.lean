import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrBCuts
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrBOut
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrBCode
open ConLecheX86.Prove.F11 (SlotRest slot_split slot_off)

namespace ConLecheX86.F2.Prove.F9.Cr.B
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- The byte offset of the slot of kind 5 of `key` in the walk area. -/
theorem cc_off5 (key : BitVec 64) :
    5242880 + 16 * slotOf key = 16 * kslot crKind (slotOf key) := by
  unfold kslot crKind; simp only [kSlots]; lia

theorem cc_lt5 (key : BitVec 64) : 2 * kslot crKind (slotOf key) + 1 < aWords := by
  have hs := slotOf_lt key
  unfold kslot crKind at *
  simp only [kSlots, aWords, kWords] at *
  lia

theorem cc_off_eq (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

variable [XHost]

theorem cc_pre_miss (ans : Handle → Option Bool) (x : CArgs) (R : SepProp) (ra : Int64) (t s : MachineData)
    (v : NodeE) : (cuts ans x R ra t).pre (.miss v) s = (Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧
      Compound v ∧ ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧
      s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD x.h 0#32)) := rfl

omit [XHost] in
theorem cc_fr0 (t s : MachineData) : Fr0 t s = (s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧
    s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi) := rfl

theorem cc_mem_miss (ans : Handle → Option Bool) (x : CArgs) (R : SepProp) (ra : Int64) (t s : MachineData)
    (v : NodeE) (m : DataMem) : (cuts ans x R ra t).mem (.miss v) s m = SepProp.Satisfies (Mem0 x R ra t) m := rfl

set_option maxHeartbeats 1000000 in
theorem r_compound {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.compound v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hrax⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, hbx, h12, hdi, hok, hrep, hve, hhs, hspec, hal, hmo, hst, hlo, hA, hf64⟩ := id hargsT
  obtain ⟨hsacc, heacc, hrH, hrL, hwG, hwA, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hbxS : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hsaved.1]; exact hbx
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15S : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  obtain ⟨hk1, hk2, hk3, hk4⟩ := id hkept
  simp only [Mem0, CrCells]
  rw [← h14S, ← h15S, ← hspS]
  xrun hk
  have haddr : s.regs.rbx.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
      18446744073709551600#64) = x.A + BitVec.ofNat 64 (16 * kslot crKind (slotOf s.regs.rdi.toBitVec)) := by
    rw [hbxS, slot_off, ← cc_off5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [haddr]
  have hlt := cc_lt5 s.regs.rdi.toBitVec
  have hsl : slotOf s.regs.rdi.toBitVec < kSlots := slotOf_lt s.regs.rdi.toBitVec
  generalize hJ : kslot crKind (slotOf s.regs.rdi.toBitVec) = J at hlt ⊢
  have hj16 : 16 * J % 16 = 0 := by lia
  have hJl : 16 * J / 8 + 1 < x.aws.length := by rw [hal]; lia
  have hj : 16 * J / 16 = J := by lia
  have hsplit : (x.A ↦₆₄* x.aws) = ((x.A + BitVec.ofNat 64 (16 * J)) ↦₆₄ wKey x.aws J) ∗
      (((x.A + BitVec.ofNat 64 (16 * J) + 8#64) ↦₃₂ wGen x.aws J) ∗
        (((x.A + BitVec.ofNat 64 (16 * J) + 12#64) ↦₃₂ wRes x.aws J) ∗ SlotRest x.A x.aws (16 * J))) := by
    have h := slot_split x.A x.aws hj16 hJl
    rw [hj] at h
    exact h
  rw [hsplit]
  have hJ64 : 16 * J + 16 ≤ 8 * aWords := by simp only [aWords, kWords] at hlt ⊢; lia
  have hAw : WrOK (x.A + BitVec.ofNat 64 (16 * J)) 16 :=
    hwA.within (by rw [cc_off_eq _ (by simp only [aWords, kWords] at hJ64; lia)]; lia)
  have hAr : RdOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := RdOK.of_wr hAw
  have hrG : RdOK (s.regs.r14.toBitVec + 532#64) 4 := by rw [h14S]; exact RdOK.of_wr hwG
  generalize hAd : x.A + BitVec.ofNat 64 (16 * J) = Ad at hAw hAr ⊢
  have hback : ∀ m : DataMem, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
        FuelCell s.regs.r14.toBitVec x.f ∗ LitCell s.regs.r14.toBitVec x.lr ∗ ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗
          (s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ (s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen ∗
            (Ad ↦₆₄ wKey x.aws J ∗ (Ad + 8#64) ↦₃₂ wGen x.aws J ∗ (Ad + 12#64) ↦₃₂ wRes x.aws J ∗
              SlotRest x.A x.aws (16 * J)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) →
      m ⊨ Mem0 x R ra t := by
    intro m hm
    subst hAd
    rw [← hsplit] at hm
    simp only [Mem0, CrCells]
    rw [← h14S, ← h15S, ← hspS, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  xrun hk
  all_goals try (
    xcutm (Cut.miss v)
    · rw [cc_pre_miss, cc_fr0]
      refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, hent, hv, hcp, hans, ?_⟩
      · xn hsp
      · xn hbx0
      · xn hbp0
      · xn h120
      · xn h130
      · xn h140
      · xn h150
      · xn hdf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xn hdiT
      · xn hrax
    · rw [cc_mem_miss]
      exact hback m hm
    · show 3 < 4
      decide)
  all_goals try (xnormt; rw [hspS]; exact hretT)
  rename_i hkey hgen
  xend
  rw [← hJ] at hkey hgen
  have hhit : ans x.h = some true := by
    have h := memo_hit hmo hsl hkey hgen
    unfold CrP at h
    rw [hdiS] at h
    exact h
  refine cr_ret0 (b := true) ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ (aokf_init hal hmo hst) hhit ?_
    (hback _ hm)
  · xnormt; rw [hspS]
  · xn hdf
  · xn hbx0
  · xn hbp0
  · xn h120
  · xn h130
  · xn h140
  · xn h150
  · xn hk1
  · xn hk2
  · xn hk3
  · xn hk4
  · xnormt; rfl

theorem cc_pre_m3 (ans : Handle → Option Bool) (x : CArgs) (R : SepProp) (ra : Int64) (t s : MachineData)
    (v : NodeE) : (cuts ans x R ra t).pre (.m3 v) s = (Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧
      Compound3 v ∧ ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v) := rfl

theorem cc_mem_m3 (ans : Handle → Option Bool) (x : CArgs) (R : SepProp) (ra : Int64) (t s : MachineData)
    (v : NodeE) (m : DataMem) : (cuts ans x R ra t).mem (.m3 v) s m = SepProp.Satisfies (Mem0 x R ra t) m := rfl

set_option maxHeartbeats 1000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.c3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, hbx, h12, hdi, hok, hrep, hve, hhs, hspec, hal, hmo, hst, hlo, hA, hf64⟩ := id hargsT
  obtain ⟨hsacc, heacc, hrH, hrL, hwG, hwA, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hbxS : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hsaved.1]; exact hbx
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15S : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  obtain ⟨hk1, hk2, hk3, hk4⟩ := id hkept
  simp only [Mem0, CrCells]
  rw [← h14S, ← h15S, ← hspS]
  xrun hk
  have haddr : s.regs.rbx.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
      18446744073709551600#64) = x.A + BitVec.ofNat 64 (16 * kslot crKind (slotOf s.regs.rdi.toBitVec)) := by
    rw [hbxS, slot_off, ← cc_off5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [haddr]
  have hlt := cc_lt5 s.regs.rdi.toBitVec
  have hsl : slotOf s.regs.rdi.toBitVec < kSlots := slotOf_lt s.regs.rdi.toBitVec
  generalize hJ : kslot crKind (slotOf s.regs.rdi.toBitVec) = J at hlt ⊢
  have hj16 : 16 * J % 16 = 0 := by lia
  have hJl : 16 * J / 8 + 1 < x.aws.length := by rw [hal]; lia
  have hj : 16 * J / 16 = J := by lia
  have hsplit : (x.A ↦₆₄* x.aws) = ((x.A + BitVec.ofNat 64 (16 * J)) ↦₆₄ wKey x.aws J) ∗
      (((x.A + BitVec.ofNat 64 (16 * J) + 8#64) ↦₃₂ wGen x.aws J) ∗
        (((x.A + BitVec.ofNat 64 (16 * J) + 12#64) ↦₃₂ wRes x.aws J) ∗ SlotRest x.A x.aws (16 * J))) := by
    have h := slot_split x.A x.aws hj16 hJl
    rw [hj] at h
    exact h
  rw [hsplit]
  have hJ64 : 16 * J + 16 ≤ 8 * aWords := by simp only [aWords, kWords] at hlt ⊢; lia
  have hAw : WrOK (x.A + BitVec.ofNat 64 (16 * J)) 16 :=
    hwA.within (by rw [cc_off_eq _ (by simp only [aWords, kWords] at hJ64; lia)]; lia)
  have hAr : RdOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := RdOK.of_wr hAw
  have hrG : RdOK (s.regs.r14.toBitVec + 532#64) 4 := by rw [h14S]; exact RdOK.of_wr hwG
  generalize hAd : x.A + BitVec.ofNat 64 (16 * J) = Ad at hAw hAr ⊢
  have hback : ∀ m : DataMem, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
        FuelCell s.regs.r14.toBitVec x.f ∗ LitCell s.regs.r14.toBitVec x.lr ∗ ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗
          (s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ (s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen ∗
            (Ad ↦₆₄ wKey x.aws J ∗ (Ad + 8#64) ↦₃₂ wGen x.aws J ∗ (Ad + 12#64) ↦₃₂ wRes x.aws J ∗
              SlotRest x.A x.aws (16 * J)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) →
      m ⊨ Mem0 x R ra t := by
    intro m hm
    subst hAd
    rw [← hsplit] at hm
    simp only [Mem0, CrCells]
    rw [← h14S, ← h15S, ← hspS, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  xrun hk
  all_goals try (
    xcutm (Cut.m3 v)
    · rw [cc_pre_m3, cc_fr0]
      refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, hent, hv, hcp, hans⟩
      · xn hsp
      · xn hbx0
      · xn hbp0
      · xn h120
      · xn h130
      · xn h140
      · xn h150
      · xn hdf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xn hdiT
    · rw [cc_mem_m3]
      exact hback m hm
    · show 3 < 4
      decide)
  all_goals try (xnormt; rw [hspS]; exact hretT)
  rename_i hkey hgen
  xend
  rw [← hJ] at hkey hgen
  have hhit : ans x.h = some true := by
    have h := memo_hit hmo hsl hkey hgen
    unfold CrP at h
    rw [hdiS] at h
    exact h
  refine cr_ret0 (b := true) ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ (aokf_init hal hmo hst) hhit ?_
    (hback _ hm)
  · xnormt; rw [hspS]
  · xn hdf
  · xn hbx0
  · xn hbp0
  · xn h120
  · xn h130
  · xn h140
  · xn h150
  · xn hk1
  · xn hk2
  · xn hk3
  · xn hk4
  · xnormt; rfl

end ConLecheX86.F2.Prove.F9.Cr.B
