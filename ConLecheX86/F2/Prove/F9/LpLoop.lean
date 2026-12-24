import ConLecheX86.F2.Prove.F9.LpSecond
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_lloop {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs)
    (hc : (lpGoQ ans fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go")) (R : SepProp)
    (ra : Int64) (t : MachineData) (us : List Handle) (j : Nat) (aws : List (BitVec 64)) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.lloop us j aws) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h123, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, hr13, hjl, hpre, haok⟩ := hpre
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
  have hwds : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  have hlw := hlive.2.1
  rw [hwds] at hlw
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh3 : s.regs.rbp.toBitVec.toNat + 2 + 1 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  obtain ⟨hlen, hlen32⟩ := ls_len hwf.toWF har hv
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
  xstep 2
  rw [hbp, hlen]
  set_option maxHeartbeats 1000000 in
  xstep 2
  case ht =>
    rename_i heq
    have hjeq : j = us.length := by
      have h := heq
      rw [hr13] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; simp only [Handle] at *; lia
    xcut (.mark (.ls us) aws)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, ?_, haok⟩
      rw [ls_step hspec hv hlp]
      exact allA_true fun i hi => (hpre i (by lia)).2
    · exact hmem3 aws m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm)
    · lia
  case h.hf.h =>
  rename_i hne
  have hjlt : j < us.length := by
    have : j ≠ us.length := fun e => by rw [hr13, e] at hne; simp at hne
    lia
  have hoff : (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + s.regs.r13.toBitVec * 4#64 + 16#64 -
      s.regs.r15.toBitVec).toNat = 4 * x.h + 16 + 4 * j := by
    have hB := s.regs.r15.toBitVec.isLt
    rw [hr13, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_mul, hbp]
    simp only [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hrd := X86WP.RdOK.within hrB (n := 4) (ea := s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 +
    s.regs.r13.toBitVec * 4#64 + 16#64) (by rw [hoff]; simp only [Handle] at *; lia)
  have hmr : X86WP.MemRd (SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ padT t) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
      (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + s.regs.r13.toBitVec * 4#64 + 16#64) .W32
      ((x.us.getD (x.h + 4 + j) 0#32).setWidth 32) := by
    rw [show x.h + 4 + j = (4 * x.h + 16 + 4 * j) / 4 by simp only [Handle]; lia]
    exact MemRd.of_words32_in_lowU (by xent) hoff (by simp only [Handle]; lia) (by decide)
      (by simp only [Handle] at *; lia)
  set_option maxHeartbeats 300000 in
  xstep 2
  have hpre' : ∀ i (hi : i < j), ans us[i] = some true := fun i hi => by
    obtain ⟨_, h⟩ := hpre i hi; exact h
  obtain ⟨hkr, hklt, hkv⟩ := ls_kid hwf.toWF har hv hjlt
  rw [hkr]
  refine wpS_callLp (y := { x with h := us[j] }) (aws := aws) (F := G3 R ra t s) (by xtgt) hc ?_ h14s h15s
    hbxs h12s ?_ hwf har hkv hps hspec haok.1 haok.2.1 haok.2.2.1 hlo hA (fun _ => hklt) hrB0 hrP0 hrL0 hwG0 hwA hneed harea
    hal0 hdf ?_ ?_
  · simp only [LpCells, G3]
    rw [← h14s, ← h15s, ← h12s]
    xent
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 us[j])).toNat = us[j]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Handle] at hklt hh32 ⊢; lia
  · intro s2 aws' hb hl' hm' hs' hlive'
    have haok' := AOK.trans haok hl' hm' hs' hlive'
    simp only [LpCells, G3]
    rw [← h14s, ← h15s, ← h12s]
    rcases hb.split with ⟨hr0, hb⟩ | ⟨hr1, hb⟩
    · have hr0 : s2.regs.rax.toBitVec = 0#64 := hr0
      have hans : LpNo ans x.h s2.regs := hb.imp_left fun hb => by
        rw [ls_step hspec hv hlp]; exact allA_false hjlt hpre' hb
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      exact lp_retA3 (aws := aws') (by lia)
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx3, rfl, h123, rfl, h143, h153⟩ hkept
        haok' (LpNo.ans hans hr0) (hmem3 aws' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm))
    · have hr1 : s2.regs.rax.toBitVec = 1#64 := hr1
      xrun hk
      all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      xcut (.lloop us (j + 1) aws')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hlp, ?_, by lia, ?_, haok'⟩
        · rw [hr13]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
        · intro i hi
          refine ⟨by lia, ?_⟩
          rcases Nat.lt_or_ge i j with h | h
          · exact hpre' i h
          · have : i = j := by lia
            subst this; exact hb
      · exact hmem3 aws' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm)
      · lia
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩, anyG3 hm'⟩))
