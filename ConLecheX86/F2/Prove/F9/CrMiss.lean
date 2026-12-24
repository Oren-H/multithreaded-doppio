import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.Prove.F9.LpFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells IsPlace)
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- The frame of a call of `cr_go` from `cr_go__miss` (`s` = the state at the cut, before the push): the pushed
`rbp`, the return cell, the caller's frame. -/
def F1 (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R

theorem anyDrop {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem anyF1 {R : SepProp} {ra : Int64} {s : MachineData} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F1 R ra s) :
    m ⊨ anyHeap ∗ R := by
  simp only [F1] at hm; exact anyDrop (anyDrop hm)

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs)
    (hc : MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go"))
    (R : SepProp) (ra : Int64) (t : MachineData)
    (v : NodeE) (nst : NumSt) : (cuts ans x R ra t).Region (OutC ans x R ra t) (.miss v nst) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hrax, ⟨i, hi, hcx⟩, haok0⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, h12, hdi, hok, hrep, -, hhs, hspec, -, hlo, hf64⟩,
    ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hsacc0 := hsacc
  have hwf := hok.wf
  have har := hok.arena
  have haok : AOKf ans x nst x.f := ⟨haok0, Nat.le_refl _⟩
  have hmo := haok0.1
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo64 : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsplit := split_ret (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hW : WrOK (s.regs.rsp.toBitVec - 8#64) 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  have hlive := rd_live2 hok hv
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  rw [← h15s] at hwB
  have htag8 : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf (.e v)) := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
  have htk : ∀ k, k < 256 → BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 k → tagOf (.e v) = k :=
    fun k hk h => ConLecheX86.Prove.F9.Lp.tag_eq (htag8.symm.trans h) hk
  have htn : ∀ k, k < 256 → (BitVec.setWidth 8 s.regs.rax.toBitVec == BitVec.ofNat 8 k) = false →
      tagOf (.e v) ≠ k := by
    intro k hk h e; rw [htag8, e] at h; simp at h
  have hfr1 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp.toBitVec = packW s.regs.rcx.toBitVec s.regs.rdi.toBitVec → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by rw [h1, hsp], h2.trans hsaved.1, h3.trans hsaved.2.2.1, h4.trans hsaved.2.2.2.1,
      h5.trans hsaved.2.2.2.2.1, h6.trans hsaved.2.2.2.2.2, ⟨i, hi, by rw [h7, hcx, hdiT]⟩, hdi, h8, h9⟩
  have hmem1 : ∀ (nst' : NumSt) (f' : Nat) (m : Mem 64),
      m ⊨ CrCells x nst' f' (s.regs.rsp.toBitVec - 8#64) ∗ F1 R ra s → m ⊨ Mem1 x R ra t nst' f' := by
    intro nst' f' m hm
    simp only [Mem1, F1] at hm ⊢
    rw [← hsp, ← hsaved.2.1]
    xsep hm
  simp only [Mem0, CrCells, StoreCells2]
  rw [← h15s, ← hsp, memRegion_zero, hsplit]
  xrun hk
  · xcut (.second v nst x.f)
    · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hcp,
        hans.trans (step_fvar (htk 2 (by decide) (by assumption))), haok⟩
    · exact hmem1 nst x.f m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm)
  · xcut (.proj v nst)
    · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hcp, htk 11 (by decide) (by assumption), hans, haok0⟩
    · exact hmem1 nst x.f m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm)
  · have hk1 : K1 v := k1_of_tag hcp (htn 2 (by decide) (by assumption)) (htn 11 (by decide) (by assumption))
    obtain ⟨hk1r, hk1lt, hkv⟩ := kid1_read hwf har hv hcp hk1
    have hstep := hans.trans (step_k1 hk1)
    rw [hdis, hk1r]
    generalize hwp : s.regs.rcx.toBitVec <<< 31 + s.regs.rdi.toBitVec = w
    generalize s.regs.rcx.toBitVec <<< 31 = c31
    refine wpS_callCr (y := { x with h := kid1 v }) (nst := nst) (fu := x.f) (F := F1 R ra s) (by xtgt) hc ?_
      h14s h15s h12s ?_ hok hrep hkv hhs hspec hmo hlo hf64 hk1lt hsacc0 heacc hrH hrL hwN
      (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia) harea hal0 hdf ?_ ?_ ?_
    · simp only [CrCells, StoreCells2, F1]
      rw [← h15s]
      xent
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk1lt hh32 ⊢; lia
    · intro s2 b nst' f' hb hrax2 hm' hn' hf'
      have haok' := AOKf.trans haok hm' hn' hf'
      simp only [CrCells, StoreCells2, F1]
      rw [← h15s]
      cases b
      · have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
        have hans0 : ans x.h = some false := by rw [hstep, hb]; rfl
        xrun hk
        all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                       rw [hr0] at h; exact absurd h (by decide))
        xend
        exact cr_ret1 (nst := nst') (f := f') (b := false) (by lia)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept haok' hans0 hr0
          (hmem1 nst' f' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm))
      · have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
        xrun hk
        all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                       rw [hr1] at h; exact absurd h (by decide))
        xcut (.second v nst' f')
        · refine ⟨hfr1 _ rfl rfl rfl rfl rfl rfl hwp.symm rfl hkept, hent, hv, hcp, ?_, haok'⟩
          rw [hstep, hb]; rfl
        · exact hmem1 nst' f' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm)
    · intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩)))
    · intro st h
      refine Runs.done (Or.inl (Or.inr ⟨h.1, h.2.1.trans hsaved.2.2.2.2.1, h.2.2.1.trans hsaved.2.2.2.2.2, h.2.2.2.1, Kept.intro, ?_⟩))
      rw [← hsp]
      exact Satisfies.mono (whole_upC haok (by lia) _ _ R) h.2.2.2.2

end ConLecheX86.F2.Prove.F9.Cr
