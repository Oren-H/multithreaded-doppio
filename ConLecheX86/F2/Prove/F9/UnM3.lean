import ConLecheX86.F2.Prove.F9.UnMiss
import ConLecheX86.F2.Prove.F9.UnCall
import ConLecheX86.Hand.F2.Prove.F9.R2.UcM3
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (tag_eq tag2 tag11)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Uc
open ConLecheX86.F2.Prove.F9.Uc.R2 (split1 anyAbs)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells Place IsPlace)

namespace ConLecheX86.F2.Prove.F9.Un
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_m3 {k : Nat} (hk : XInfixAt code_go k) (ans : Handle → Option Bool) (x : NArgs)
    (hc : MeetsW (unGoBelow ans x.h) Full 0 (Kraken.Labels.label! "uw_go")) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) (c : NumSt) :
    (cuts ans x R ra t).Region (Out ans x R ra t) (.m3 v c) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, ⟨i, hi, hcx⟩, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbp0, h13, hdi, hmd, hwf, har, hvE, hspec, hmo, hlo⟩,
    ⟨hrB, hwS, hwN, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h13s : s.regs.r13.toBitVec.toNat = x.md := by rw [hsaved.2.2.2.1]; exact h13
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbps : s.regs.rbp.toBitVec.toNat < 2 ^ 32 := by rw [hsaved.2.1]; exact hbp0
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsplit := split1 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hW : WrOK (s.regs.rsp.toBitVec - 8#64) 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hneed : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlive := rd_live2 hwf har hv
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; lia
  have hh1 : s.regs.rdi.toBitVec.toNat + 1 < x.us.length := by lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hrB0 := hrB
  have hfr1 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 →
      s2.regs.rbx = s.regs.rbx → s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 →
      s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h2b h3 h4 h5 h6 h7 h8
    refine ⟨by rw [h1, hsp], h2.trans hsaved.1, h2b.trans hsaved.2.2.1, h3.trans hsaved.2.2.2.1,
      h4.trans hsaved.2.2.2.2.1,
      h5.trans hsaved.2.2.2.2.2, by rw [h6]; exact hdis, h7, h8⟩
  have hmem1 : ∀ (c' : NumSt) (m : Mem 64),
      m ⊨ UnCells x c' (s.regs.rsp.toBitVec - 8#64) ∗ F1 R ra s i → m ⊨ Mem1 x R ra t c' i := by
    intro c' m hm
    simp only [Mem1, F1] at hm ⊢
    rw [← hsp, ← hsaved.2.1]
    xsep hm
  obtain ⟨hk1r, hk1lt⟩ := kid1_rd3 hwf.toWF har hv hcp
  obtain ⟨hk2r, hk2lt⟩ := kid2_rd3 hwf.toWF har hv hcp
  obtain ⟨hkv1, hkv2⟩ := kids3_nodeE hwf.toWF hv hcp
  have hstep := step_c3 hspec hv hcp
  simp only [Mem0, UnCells]
  rw [← h14s, ← h15s, ← hsp, memRegion_zero, hsplit]
  rw [← h15s] at hrB
  have hpk : s.regs.rbp.toBitVec ||| s.regs.rcx.toBitVec <<< 32 = packB i.off s.regs.rbp.toBitVec := by unfold packB; rw [hcx]
  xstep 4
  rw [hpk]
  xrun hk
  rw [hdis, hk1r]
  refine wpS_callUn (y := { x with h := kid1 v }) (c := c) (F := F1 R ra s i) (by xtgt) hc ?_ h14s h15s
    (by show s.regs.rdi.toBitVec.toNat < _; rw [hdis]; exact hh32) h13s ?_ hmd hwf har hkv1 hspec haok.1 hlo hk1lt hrB0 hwS hwN hneed harea hal0 hdf ?_ ?_ ?_
  · simp only [UnCells, F1]
    rw [← h14s, ← h15s]
    xent
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Handle] at hk1lt hh32 ⊢; lia
  · intro s2 b c' hb hrax2 hm' hs'
    have haok' := AOK.trans haok hm' hs'
    simp only [UnCells, F1]
    rw [← h15s]
    cases b
    ·
      have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
      have hans0 : ans x.h = some false := by rw [hstep, hb]; rfl
      xrun hk
      all_goals try (exfalso
                     have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      exact un_ret1 (c := c') (i := i) (b := false) (by rw [← hspN]; lia)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            ⟨hsaved.1, (UInt64.toBitVec_inj.mp (low_pack i.off hbps)).trans hsaved.2.1, hsaved.2.2⟩ hkept haok' hans0 hr0
        (hmem1 c' m (by simp only [UnCells, F1]; rw [← h15s]; xsep hm))
    ·
      have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
      xrun hk
      all_goals try (exfalso
                     have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      rw [hdis, hk2r]
      refine wpS_callUn (y := { x with h := kid2 v }) (c := c') (F := F1 R ra s i) (by xtgt) hc ?_ h14s h15s
        (by show s.regs.rdi.toBitVec.toNat < _; rw [hdis]; exact hh32) h13s ?_ hmd hwf har hkv2 hspec hm' hlo hk2lt hrB0 hwS hwN hneed harea hal0 rfl ?_ ?_ ?_
      · simp only [UnCells, F1]
        rw [← h15s]
        xent
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [Handle] at hk2lt hh32 ⊢; lia
      · intro s3 b2 c'' hb2 hrax3 hm'' hs''
        have haok'' := AOK.trans haok' hm'' hs''
        have hans2 : ans x.h = some b2 := by
          rw [hstep, show ans (kid1 v) = some true from hb, ConLecheX86.Prove.F9.Lp.andA_true]; exact hb2
        simp only [UnCells, F1]
        rw [← h15s]
        cases b2
        ·
          have hr0 : s3.regs.rax.toBitVec = 0#64 := hrax3
          xrun hk
          all_goals try (exfalso
                         have h : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
                         rw [hr0] at h; exact absurd h (by decide))
          xend
          exact un_ret1 (c := c'') (i := i) (b := false) (by rw [← hspN]; lia)
            (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            ⟨hsaved.1, (UInt64.toBitVec_inj.mp (low_pack i.off hbps)).trans hsaved.2.1, hsaved.2.2⟩ hkept haok'' hans2 hr0
            (hmem1 c'' m (by simp only [UnCells, F1]; rw [← h15s]; xsep hm))
        ·
          have hr1 : s3.regs.rax.toBitVec = 1#64 := hrax3
          xrun hk
          all_goals try (exfalso
                         have h : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
                         rw [hr1] at h; exact absurd h (by decide))
          xcut (.mark v c'' i)
          · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hans2, hi, haok''⟩
          · exact hmem1 c'' m (by simp only [UnCells, F1]; rw [← h15s]; xsep hm)
      ·
        intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩)))
      ·
        intro st h
        refine Runs.done (Or.inl (Or.inr ⟨h.1, h.2.1.trans hsaved.1, h.2.2.1.trans hsaved.2.2.2.2.1, h.2.2.2.1.trans hsaved.2.2.2.2.2, h.2.2.2.2.1, Kept.intro, ?_⟩))
        rw [← hsp]
        exact Satisfies.mono (whole_up x (by lia) (by rw [hsp]; exact hsa.2.1) _ _ R) h.2.2.2.2.2
  ·
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩)))
  ·
    intro st h
    refine Runs.done (Or.inl (Or.inr ⟨h.1, h.2.1.trans hsaved.1, h.2.2.1.trans hsaved.2.2.2.2.1, h.2.2.2.1.trans hsaved.2.2.2.2.2, h.2.2.2.2.1, Kept.intro, ?_⟩))
    rw [← hsp]
    exact Satisfies.mono (whole_up x (by lia) (by rw [hsp]; exact hsa.2.1) _ _ R) h.2.2.2.2.2

end ConLecheX86.F2.Prove.F9.Un
