import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec PsOK names lpKind LpP kid1 kid2 kid3 rest2 tag_eq
  cut_ans leaf_ans param_lt tag20 words32RO_split0)
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

variable [XHost]

theorem r_entry {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs : BaseArgs ans x s := by simp only [BaseArgs] at hargsT ⊢; rw [hregs]; exact hargsT
  have hacc : (lpGoC ans).acc x s := by simp only [lpGoC, lpGoQ] at haccT ⊢; rw [hregs]; exact haccT
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v, hv, hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩ := hargs0
  obtain ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩ := hacc0
  obtain ⟨hl1, hl2, hl3, hl4⟩ := rd_live2 hwf har hv
  have hlpI : (x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔ x.st.hasLP x.h = false := by
    rw [hdi]; exact rd_lp2 har hv
  have hlpB : (x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false → x.st.hasLP x.h = true := by
    intro hb
    cases hc : x.st.hasLP x.h
    · exact absurd (hlpI.2 hc) (by simpa using hb)
    · rfl
  have htagI : BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.ofNat 8 (tagOf v) := by
    rw [hdi]; exact rd_tag2 har hv
  have haok := aok_init (ans := ans) hal hmo hst
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  rw [show (lpGoC ans).pre x t.noMem = LpCells x x.aws t.regs.rsp.toBitVec from rfl]
  simp only [LpCells]
  rw [← h14, ← h15, ← h12, ← hsp]
  rw [← h14] at hrL hwG
  rw [← h15] at hrB
  rw [← h12] at hrP
  have hh : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [hdi]; simp only [Handle] at *; omega
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0, LpCells]
    rw [← h14, ← h15, ← h12, ← hsp, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  xrun hk
  · xcut (.c3 v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        compound3_of_tag (tag_eq (htagI.symm.trans ‹_›) (by decide)) (by decide), hlpB ‹_›⟩
    · exact hmem0 m hm
  · xcut .t1
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hlpB ‹_›, ?_⟩
      show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
      rw [hdi]
    · exact hmem0 m hm
  · xend
    exact lp_retA0 (aws := x.aws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok (.inr ⟨rfl, rfl⟩) (hmem0 m hm)
  · xend
    exact lp_ret0 (aws := x.aws) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept haok (cut_ans hspec hv hkd (hlpI.1 ‹_›)) rfl (hmem0 m hm)

theorem r_t1 {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) .t1 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hlpT, hrax⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v, hv, hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  obtain ⟨hl1, hl2, hl3, hl4⟩ := rd_live2 hwf har hv
  have hps0 := hps
  obtain ⟨hps1, hps2⟩ := hps0
  have haok := aok_init (ans := ans) hal hmo hst
  have htag8 : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf v) := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
  have htk : ∀ k, BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 k → k < 256 → tagOf v = k :=
    fun k h hk => tag_eq (htag8.symm.trans h) hk
  have hh2 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by rw [hdis]; simp only [Handle] at *; omega
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  simp only [Mem0, LpCells]
  rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, words32RO_split0 _ _ hps1]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ((s.regs.r12.toBitVec ↦₃₂ᵣ x.pv.getD 0 0#32) ∗
        ConLecheX86.Prove.F9.pointsToWords32RO (s.regs.r12.toBitVec + 4#64) (x.pv.drop 1)) ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0, LpCells]
    rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, words32RO_split0 _ _ hps1]
    exact SepProp.Satisfies.mono (by xent) hm
  xrun hk
  all_goals try (
    xcut (.compound v) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv,
        compound_of_tag (htk _ ‹_› (by decide)) (by decide), hlpT, hrax⟩
    | exact hmem0 m hm)
  all_goals try (
    xcut (.c3 v) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv,
        compound3_of_tag (htk _ ‹_› (by decide)) (by decide), hlpT⟩
    | exact hmem0 m hm)
  all_goals try (xend; exact lp_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm)
  all_goals try (xend; exact lp_retA0 (aws := x.aws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok (.inr ⟨rfl, rfl⟩) (hmem0 m hm))
  all_goals try (
    xend
    exact lp_ret0 (aws := x.aws) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
        hkept haok (leaf_ans hspec hv hkd (htk _ ‹_› (by decide)) (by decide)) rfl (hmem0 m hm))
  · obtain ⟨nm, hvn⟩ := tag20 (htk 20 ‹_› (by decide))
    subst hvn
    have hnm : (nm : Nat) < x.h := param_lt hwf.toWF hv
    have hf : u64At x.us (x.h + 2) = pack nm 0 := rd_fields2 har hv
    have hlo32 : x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 nm :=
      (u64At_pack hf (by simp only [Handle] at hnm hh32 ⊢; omega) (by decide)).1
    xcut (.scan nm 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlpT, ?_⟩
      rw [hdis, hlo32]
      refine ⟨by simp only [Handle] at hnm hh32 ⊢; omega, ?_, rfl, trivial, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hnm hh32 ⊢; omega
    · exact hmem0 m hm

end ConLecheX86.F2.Prove.F9.Lp
