import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.F2.Prove.F9.LpCode2
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.F2.Prove.F9.LpCall
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.F9.LpOut

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

/-- The stack area up to `r` is the three words below `r` and the area below them. -/
theorem split3 {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 24) hlo, e24]
  have s1 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s2 := memRegion_split (r - 24#64 + BitVec.ofNat 64 8) 8 8 (by lia)
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : r - BitVec.ofNat 64 24 = r - 24#64 := rfl
  rw [e1, e2] at s2
  rw [e1, s2] at s1
  rw [e0, s1]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8)]

/-- The caller's frame around a call of `lp_go` from a compound frame (`s` = the state at `lp_go__miss`; the third
pushed word is `s`'s `rcx`, the slot address). -/
def F3 (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ R

theorem anyAbs {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem anyF3 {R : SepProp} {ra : Int64} {s : MachineData} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F3 R ra s) :
    m ⊨ anyHeap ∗ R := by
  simp only [F3] at hm; exact anyAbs (anyAbs (anyAbs (anyAbs hm)))

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_miss {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs)
    (hc : (lpGoQ ans fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go")) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hlp, hrax, hrcx⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v', hv', hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have haok := aok_init (ans := ans) hal hmo hst
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 6291456#64 := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsplit := split3 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hW : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [hdis]; simp only [Handle] at *; lia
  have hh2 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by rw [hdis]; simp only [Handle] at *; lia
  have hrB0 := hrB
  have hrP0 := hrP
  have hrL0 := hrL
  have hwG0 := hwG
  have htag8 : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf v) := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
  have htk : ∀ k, k < 256 → BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 k → tagOf v = k :=
    fun k hk h => tag_eq (htag8.symm.trans h) hk
  have htn : ∀ k, k < 256 → (BitVec.setWidth 8 s.regs.rax.toBitVec == BitVec.ofNat 8 k) = false →
      tagOf v ≠ k := by
    intro k hk h e; rw [htag8, e] at h; simp at h
  have hfr3 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi →
      s2.df = false → Kept t s2 → Fr3 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨by rw [h1, hsp], h2.trans hsaved.1, h3.trans hsaved.2.2.1, h4.trans hsaved.2.2.2.2.1,
      h5.trans hsaved.2.2.2.2.2, by rw [h6]; exact hdis, h7, h8⟩
  simp only [Mem0, LpCells]
  rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, hsplit]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  xrun hk
  iterate 3
    · xcut (.second v x.aws)
      · have h21 := htn 21 (by decide) (by assumption)
        have ht : tagOf v = 4 ∨ tagOf v = 2 ∨ tagOf v = 11 := by
          first
          | exact Or.inl (htk 4 (by decide) (by assumption))
          | exact Or.inr (Or.inl (htk 2 (by decide) (by assumption)))
          | exact Or.inr (Or.inr (htk 11 (by decide) (by assumption)))
        refine ⟨hfr3 _ rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hcp, ?_, ?_, h21, hlp,
          step_k2 hspec hv hlp ht, haok⟩ <;> rcases ht with h | h | h <;> rw [h] <;> decide
      · simp only [Mem3, LpCells]
        rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← h12s, ← hrcx]
        xsep hm
  · have hk1 : K1 v := k1_of_tag hcp (htn 21 (by decide) (by assumption)) (htn 4 (by decide) (by assumption))
      (htn 2 (by decide) (by assumption)) (htn 11 (by decide) (by assumption))
    obtain ⟨hk1r, hk1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
    have hkv := kid1_kind hwf.toWF hv hk1
    have hstep := step_k1 hspec hv hlp hk1
    rw [hdis, hk1r]
    refine wpS_callLp (y := { x with h := kid1 v }) (aws := x.aws) (F := F3 R ra s) (by xtgt) hc ?_ h14s h15s
      hbxs h12s ?_ hwf har hkv hps hspec hal hmo hst hlo hA (fun _ => hk1lt) hrB0 hrP0 hrL0 hwG0 hwA ?_ ?_ ?_ hdf ?_ ?_
    · simp only [LpCells, F3]
      rw [← h14s, ← h15s, ← h12s]
      xent
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk1lt hh32 ⊢; lia
    · show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · have := hsa.below (n := 32) (by lia)
      rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      exact this
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · intro s2 aws' hb hl' hm' hs' hlive'
      have haok' := AOK.trans haok hl' hm' hs' hlive'
      have hrdT : BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 (tagOf v) := rd_tag2 har hv
      simp only [LpCells, F3]
      rw [← h14s, ← h15s, ← h12s]
      have htk' : ∀ k, k < 256 → BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 k → tagOf v = k :=
        fun k hk h => tag_eq (hrdT.symm.trans h) hk
      have htn' : ∀ k, k < 256 → (BitVec.setWidth 8 (x.us.getD x.h 0#32) == BitVec.ofNat 8 k) = false →
          tagOf v ≠ k := by
        intro k hk h e; rw [hrdT, e] at h; simp at h
      have h21 := htn 21 (by decide) (by assumption)
      have hmem3 : ∀ m, m ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
          ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws') ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ R →
          m ⊨ Mem3 x R ra t aws' := by
        intro m hm
        simp only [Mem3, LpCells]
        rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← h12s, ← hrcx]
        xsep hm
      rcases hb.split with ⟨hr0, hb⟩ | ⟨hr1, hb⟩
      · have hr0 : s2.regs.rax.toBitVec = 0#64 := hr0
        have hans : LpNo ans x.h s2.regs := hb.imp_left fun hb => by rw [hstep, hb]; rfl
        xrun hk
        all_goals try simp only [hdis] at *
        all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                       rw [hr0] at h; exact absurd h (by decide))
        xend
        exact lp_retA3 (aws := aws') (by rw [← hspN]; lia)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          haok' (LpNo.ans hans hr0) (hmem3 m hm)
      · have hr1 : s2.regs.rax.toBitVec = 1#64 := hr1
        xrun hk
        all_goals try simp only [hdis] at *
        all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                       rw [hr1] at h; exact absurd h (by decide))
        iterate 2
          · have ht : tagOf v = 3 ∨ tagOf v = 17 := by
              first
              | exact Or.inl (htk' 3 (by decide) (by assumption))
              | exact Or.inr (htk' 17 (by decide) (by assumption))
            have hone : isOne v = true := by rw [isOne_eq]; rcases ht with h | h <;> rw [h] <;> rfl
            xcut (.mark v aws')
            · refine ⟨hfr3 _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok'⟩
              rw [hstep, hb, andA_true, hone]; rfl
            · exact hmem3 m hm
        · have h3 := htn' 3 (by decide) (by assumption)
          have h17 := htn' 17 (by decide) (by assumption)
          have hone : isOne v = false := by rw [isOne_eq]; simp [h3, h17]
          xcut (.second v aws')
          · refine ⟨hfr3 _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hcp, h3, h17, h21, hlp, ?_, haok'⟩
            rw [hstep, hb, andA_true, hone]; rfl
          · exact hmem3 m hm
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 hkept, ha⟩, anyF3 hm'⟩))
  · xend
    exact lp_retA0 (aws := x.aws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok (.inr ⟨rfl, rfl⟩) (by
      simp only [Mem0, LpCells]
      rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, hsplit]; xsep hm)
  · obtain ⟨us, rfl⟩ := tag21 (htk 21 (by decide) (by assumption))
    have hlen := (ls_len hwf.toWF har hv).2
    have hh3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by
      rw [hdis]
      have hwds : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
      have := hlive.2.1
      rw [hwds] at this
      simp only [Handle] at *; lia
    have hmemL : ∀ m, m ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
        ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ R →
        m ⊨ Mem3 x R ra t x.aws := by
      intro m hm
      simp only [Mem3, LpCells]
      rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← h12s, ← hrcx]
      xsep hm
    xrun hk
    · xcut (.lloop us 0 x.aws)
      · exact ⟨hfr3 _ rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hlp, trivial, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _), haok⟩
      · exact hmemL m (by xsep hm)
      · lia
    · xend
      exact lp_retA3 (aws := x.aws) (by rw [← hspN]; lia)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok (.inr ⟨rfl, rfl⟩) (hmemL m (by xsep hm))

end ConLecheX86.F2.Prove.F9.Lp
