import ConLecheX86.F2.Prove.F9.LpSecond

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lp_go__m3`'s region**: the pushes, the first child of a 12-byte node, then `lp_go__k1`. -/
theorem r_m3 {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs)
    (hcs : (lpGoQ ans fun y _ => y.st.hasLP y.h = true ∧ y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go_set"))
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.m3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hlp, hrcx⟩ := hpre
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
  have hh1 : s.regs.rdi.toBitVec.toNat + 1 < x.us.length := by rw [hdis]; simp only [Handle] at *; lia
  obtain ⟨hk1r, hk1lt⟩ := kid1_read3 hwf.toWF har hv hcp
  obtain ⟨w1, hw1, hkd1⟩ := kid1_kind hwf.toWF hv (k1_of_c3 hcp)
  have hstep := step_c3 hspec hv hlp hcp
  have hix1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = kid1 v := by
    rw [hdis, hk1r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < x.us.length := by
    rw [hix1]; simp only [Handle] at *; lia
  have hlp1I : (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&&
      512#32 = 0#32) ↔ x.st.hasLP (kid1 v) = false := by
    rw [hix1]; exact rd_lp2 har hw1
  have hlp1B : (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&&
      512#32 == 0#32) = false → x.st.hasLP (kid1 v) = true := by
    intro hb
    cases hc : x.st.hasLP (kid1 v)
    · exact absurd (hlp1I.2 hc) (by simpa using hb)
    · rfl
  have hrB0 := hrB
  have hrP0 := hrP
  have hrL0 := hrL
  have hwG0 := hwG
  have hfr3 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi →
      s2.df = false → Kept t s2 → Fr3 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨by rw [h1, hsp], h2.trans hsaved.1, h3.trans hsaved.2.2.1, h4.trans hsaved.2.2.2.2.1,
      h5.trans hsaved.2.2.2.2.2, by rw [h6]; exact hdis, h7, h8⟩
  have hmem3 : ∀ (aws' : List (BitVec 64)) m, m ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws') ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ R →
      m ⊨ Mem3 x R ra t aws' := by
    intro aws' m hm
    simp only [Mem3, LpCells]
    rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← h12s, ← hrcx]
    xsep hm
  simp only [Mem0, LpCells]
  rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, hsplit]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  xrun hk
  · xcut (.k1 v x.aws)
    · exact ⟨hfr3 _ rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hcp, hlp,
        cut_ans hspec hw1 hkd1 (hlp1I.1 ‹_›), haok⟩
    · simp only [Mem3, LpCells]
      rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← h12s, ← hrcx]
      xsep hm
  · have hlp1 := hlp1B ‹_›
    refine wpS_callLp (y := { x with h := kid1 v }) (aws := x.aws) (F := F3 R ra s) (by xtgt) hcs ?_ h14s h15s
      hbxs h12s hix1 hwf har ⟨w1, hw1, hkd1⟩ hps hspec hal hmo hst hlo hA (fun _ => ⟨hlp1, hk1lt⟩) hrB0 hrP0 hrL0
      hwG0 hwA ?_ ?_ ?_ hdf ?_ ?_
    · simp only [LpCells, F3]
      rw [← h14s, ← h15s, ← h12s]
      xent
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
      simp only [LpCells, F3]
      rw [← h14s, ← h15s, ← h12s]
      rcases hb.split with ⟨hr0, hb⟩ | ⟨hr1, hb⟩
      · have hr0 : s2.regs.rax.toBitVec = 0#64 := hr0
        have hans : LpNo ans x.h s2.regs := hb.imp_left fun hb => by rw [hstep, hb]; rfl
        xrun hk
        all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                       rw [hr0] at h; exact absurd h (by decide))
        xend
        exact lp_retA3 (aws := aws') (by rw [← hspN]; lia)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          haok' (LpNo.ans hans hr0) (hmem3 aws' m hm)
      · have hr1 : s2.regs.rax.toBitVec = 1#64 := hr1
        xrun hk
        all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                       rw [hr1] at h; exact absurd h (by decide))
        xcut (.k1 v aws')
        · exact ⟨hfr3 _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hcp, hlp, hb, haok'⟩
        · exact hmem3 aws' m hm
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 hkept, ha⟩, anyF3 hm'⟩))
  · xend
    exact lp_retA0 (aws := x.aws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok (.inr ⟨rfl, rfl⟩) (by
      simp only [Mem0, LpCells]
      rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, hsplit]; xsep hm)

set_option maxHeartbeats 1000000 in
/-- **`lp_go__k1`'s region**: the second child of a 12-byte node, then the mark or a return of 0. -/
theorem r_k1 {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs)
    (hcs : (lpGoQ ans fun y _ => y.st.hasLP y.h = true ∧ y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go_set"))
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.k1 v aws) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h123, h143, h153, hbp, hdf, hkept⟩, hent, hv, hcp, hlp, hans1, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v', hv', hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [h123]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 6291456#64 := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hstep := step_c3 hspec hv hlp hcp
  obtain ⟨hk2r, hk2lt⟩ := kid2_read3 hwf.toWF har hv hcp
  obtain ⟨w2, hw2, hkd2⟩ := kid2_kind hwf.toWF hv (k2_of_c3 hcp)
  have hix2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = kid2 v := by
    rw [hbp, hk2r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < x.us.length := by
    rw [hix2]; simp only [Handle] at *; lia
  have hlp2I : (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&&
      512#32 = 0#32) ↔ x.st.hasLP (kid2 v) = false := by
    rw [hix2]; exact rd_lp2 har hw2
  have hlp2B : (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&&
      512#32 == 0#32) = false → x.st.hasLP (kid2 v) = true := by
    intro hb
    cases hc : x.st.hasLP (kid2 v)
    · exact absurd (hlp2I.2 hc) (by simpa using hb)
    · rfl
  have hrB0 := hrB
  have hrP0 := hrP
  have hrL0 := hrL
  have hwG0 := hwG
  simp only [Mem3, LpCells]
  rw [e1, e2, e3, e0, ← h14s, ← h15s, ← h12s]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [e3] at this; exact this
  have hmem3 : ∀ (aws' : List (BitVec 64)) m, m ⊨ LpCells x aws' s.regs.rsp.toBitVec ∗ G3 R ra t s →
      m ⊨ Mem3 x R ra t aws' := by
    intro aws' m hm
    simp only [Mem3, LpCells, G3] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Kept t s2 → Fr3 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨by rw [h1, hrs], h2.trans hbx3, h3.trans h123, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp,
      h7, h8⟩
  xrun hk
  · xcut (.mark v aws)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, ?_, haok⟩
      rw [hstep, hans1, andA_true]; exact cut_ans hspec hw2 hkd2 (hlp2I.1 ‹_›)
    · exact hmem3 aws m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm)
  · have hlp2 := hlp2B ‹_›
    refine wpS_callLp (y := { x with h := kid2 v }) (aws := aws) (F := G3 R ra t s) (by xtgt) hcs ?_ h14s h15s
      hbxs h12s hix2 hwf har ⟨w2, hw2, hkd2⟩ hps hspec haok.1 haok.2.1 haok.2.2.1 hlo hA (fun _ => ⟨hlp2, hk2lt⟩)
      hrB0 hrP0 hrL0 hwG0 hwA hneed harea hal0 hdf ?_ ?_
    · simp only [LpCells, G3]
      rw [← h14s, ← h15s, ← h12s]
      xent
    · intro s3 aws'' hb2 hl'' hm'' hs'' hlive''
      have haok'' := AOK.trans haok hl'' hm'' hs'' hlive''
      have hans : ans x.h = ans (kid2 v) := by rw [hstep, hans1, andA_true]
      simp only [LpCells, G3]
      rw [← h14s, ← h15s, ← h12s]
      rcases hb2.split with ⟨hr0, hb2⟩ | ⟨hr1, hb2⟩
      · have hr0 : s3.regs.rax.toBitVec = 0#64 := hr0
        xrun hk
        all_goals try (exfalso; have h : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
                       rw [hr0] at h; exact absurd h (by decide))
        xend
        exact lp_retA3 (aws := aws'') (by lia)
          (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx3, rfl, h123, rfl, h143, h153⟩
          hkept haok'' (LpNo.ans (hb2.imp_left hans.trans) hr0) (hmem3 aws'' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm))
      · have hr1 : s3.regs.rax.toBitVec = 1#64 := hr1
        xrun hk
        all_goals try (exfalso; have h : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
                       rw [hr1] at h; exact absurd h (by decide))
        xcut (.mark v aws'')
        · exact ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hans.trans hb2, haok''⟩
        · exact hmem3 aws'' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm)
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩, anyG3 hm'⟩))

end ConLecheX86.F2.Prove.F9.Lp
