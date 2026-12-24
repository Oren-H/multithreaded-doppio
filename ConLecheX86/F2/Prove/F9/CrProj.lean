import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells IsPlace)
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

def FrF (x : GArgs) (nst : NumSt) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  LitCell x.S x.lr ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ NumCells x.S nst ∗ G1 R ra t s

theorem anyFrF {x : GArgs} {nst : NumSt} {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ FrF x nst R ra t s) : m ⊨ anyHeap ∗ R := by
  simp only [FrF] at hm; exact anyG1 (anyDrop (anyDrop (anyDrop (anyDrop hm))))

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs)
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find")) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : NodeE) (nst : NumSt) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.proj v nst) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, ⟨i, hi, hbp⟩, hdi0, hdf, hkept⟩, hent, hv, hcp, h11, hans, haok0⟩ := hpre
  have haok : AOKf ans x nst x.f := ⟨haok0, Nat.le_refl _⟩
  have hent0 := hent
  obtain ⟨⟨h14, h15, h12, hdi, hok, hrep, -, hhs, hspec, hmo, hlo, hf64⟩,
    ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hsacc0 := hsacc
  have hwf := hok.wf
  have har := hok.arena
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [h121]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h151]; exact h15
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hok hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hnd : (nodeW s.regs.rbp.toBitVec).toNat = x.h := by rw [hbp, nodeW_pack i (by rw [hdi0]; exact hh32)]; exact hdi0
  have hh : (nodeW s.regs.rbp.toBitVec).toNat + 2 < x.img.us.length := by rw [hnd]; simp only [Handle] at *; lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from e1] at this; exact this
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  rw [← h15s] at hwB
  have hmemF : ∀ (f' : Nat) (m : Mem 64),
      m ⊨ FindCells x.toCArgs f' s.regs.rsp.toBitVec ∗ FrF x nst R ra t s → m ⊨ Mem1 x R ra t nst f' := by
    intro f' m hm
    simp only [Mem1, CrCells, FindCells, FrF, G1] at hm ⊢
    rw [e1, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by rw [h1, hrs], h2.trans hbx1, h3.trans h121, h4.trans h131, h5.trans h141, h6.trans h151,
      ⟨i, hi, by rw [h7]; exact hbp⟩, hdi0, h8, h9⟩
  obtain ⟨hk1r, hk1lt, hkv⟩ := kid1_read_proj hwf har hv h11
  have hstep := hans.trans (step_proj h11)
  unfold nodeW at hh
  simp only [Mem1, CrCells, StoreCells2]
  rw [e1, e0, ← h15s]
  xrun hk
  rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = x.h from hnd, hk1r]
  refine wpS_callFind (y := { x.toCArgs with h := kid1 v }) (fu := x.f) (F := FrF x nst R ra t s) (by xtgt) hf ?_
    h14s h15s h12s ?_ hok hrep hkv hf64 hsacc0 heacc
    (by show x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat; lia) harea hal0 hdf ?_ ?_
  · simp only [FindCells, StoreCells2, FrF, G1]
    rw [← h15s]
    xent
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Handle] at hk1lt hh32 ⊢; lia
  · intro s2 f' hres hf'
    have haok' : AOKf ans x nst f' := ⟨haok.1, hf'⟩
    have hr : s2.regs.rax.toBitVec = if findB x.st x.V (kid1 v) then 1#64 else 0#64 := hres
    simp only [FrF, G1]
    cases hfb : findB x.st x.V (kid1 v)
    · rw [hfb] at hr
      rw [hfb] at hstep
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr] at h; exact absurd h (by decide))
      xend
      exact cr_ret1 (nst := nst) (f := f') (b := false) (by lia)
        (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept haok' (by rw [hstep]; rfl) hr
        (hmemF f' m (by simp only [FrF, G1, FindCells] at hm ⊢; xsep hm))
    · rw [hfb] at hr
      rw [hfb] at hstep
      xrun hk
      all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr] at h; exact absurd h (by decide))
      xcut (.second v nst f')
      · exact ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hcp, hstep, haok'⟩
      · exact hmemF f' m (by simp only [FrF, G1, FindCells] at hm ⊢; xsep hm)
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 h141 h151 hkept, hg.2⟩, anyFrF hm'⟩)))

end ConLecheX86.F2.Prove.F9.Cr
