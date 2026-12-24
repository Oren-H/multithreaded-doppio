import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells IsPlace)
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- The frame of a call of `cr_go` from a cut with one word pushed (`s` = the state at the cut,
`s.rsp = t.rsp - 8`): the return cell, the pushed `rbp`, the caller's frame. -/
def G1 (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗ R

theorem anyG1 {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64} (hm : m ⊨ anyHeap ∗ G1 R ra t s) :
    m ⊨ anyHeap ∗ R := by
  simp only [G1] at hm; exact anyDrop (anyDrop hm)

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable [XHost]

theorem whole_G1 {ans : Handle → Option Bool} {x : GArgs} {c : NumSt} {f : Nat} {h : Handle} (hok : AOKf ans x c f) {t s : MachineData} {ra : Int64}
    (hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat) (R : SepProp) :
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (WholeC ans { x with h := h, nst := c, f := f } (s.regs.rsp.toBitVec - 8#64) ∗ G1 R ra t s) ⊢
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (WholeC ans x t.regs.rsp.toBitVec ∗ R) := by
  unfold G1
  rw [hrs, show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec from BitVec.sub_add_cancel _ _, sepConj_left_comm (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)]
  exact whole_upC hok hlo _ _ R

set_option maxHeartbeats 1000000 in
theorem r_second {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs)
    (hc : MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go")) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : NodeE) (nst : NumSt) (f : Nat) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.second v nst f) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, ⟨i, hi, hbp⟩, hdi0, hdf, hkept⟩, hent, hv, hcp, hans2, haok⟩ := hpre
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
  have hw3 := words_ge hcp
  have hu := compound_units hcp
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hnd : (nodeW s.regs.rbp.toBitVec).toNat = x.h := by rw [hbp, nodeW_pack i (by rw [hdi0]; exact hh32)]; exact hdi0
  have hh : (nodeW s.regs.rbp.toBitVec).toNat + 3 < x.img.us.length := by rw [hnd]; simp only [Handle] at *; lia
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from e1] at this; exact this
  have hf64' : f < 2 ^ 64 := by have := haok.2; lia
  have hrdT : BitVec.setWidth 8 (x.img.us.getD (nodeW s.regs.rbp.toBitVec).toNat 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
    rw [hnd]; exact rd_tag2 har hv
  have htk' : ∀ k, k < 256 → BitVec.setWidth 8 (x.img.us.getD (nodeW s.regs.rbp.toBitVec).toNat 0#32) = BitVec.ofNat 8 k →
      tagOf (.e v) = k :=
    fun k hk h => ConLecheX86.Prove.F9.Lp.tag_eq (hrdT.symm.trans h) hk
  have htn' : ∀ k, k < 256 → (BitVec.setWidth 8 (x.img.us.getD (nodeW s.regs.rbp.toBitVec).toNat 0#32) == BitVec.ofNat 8 k) = false →
      tagOf (.e v) ≠ k := by
    intro k hk h e; rw [hrdT, e] at h; simp at h
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  rw [← h15s] at hwB
  have hmem1 : ∀ (nst' : NumSt) (f' : Nat) (m : Mem 64),
      m ⊨ CrCells x nst' f' s.regs.rsp.toBitVec ∗ G1 R ra t s → m ⊨ Mem1 x R ra t nst' f' := by
    intro nst' f' m hm
    simp only [Mem1, G1] at hm ⊢
    rw [e1, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by rw [h1, hrs], h2.trans hbx1, h3.trans h121, h4.trans h131, h5.trans h141, h6.trans h151,
      ⟨i, hi, by rw [h7]; exact hbp⟩, hdi0, h8, h9⟩
  unfold nodeW at hh hrdT htk' htn'
  simp only [Mem1, CrCells, StoreCells2]
  rw [e1, e0, ← h15s]
  xrun hk
  obtain ⟨hk2r, hk2lt, hkv⟩ := kid2_read hwf har hv hcp
  rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = x.h from hnd, hk2r]
  refine wpS_callCr (y := { x with h := kid2 v }) (nst := nst) (fu := f) (F := G1 R ra t s) (by xtgt) hc ?_
    h14s h15s h12s ?_ hok hrep hkv hhs hspec haok.1.1 hlo hf64' hk2lt hsacc0 heacc
    hrH hrL hwN hneed harea hal0 hdf ?_ ?_ ?_
  · simp only [CrCells, StoreCells2, G1]
    rw [← h15s]
    xent
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Handle] at hk2lt hh32 ⊢; lia
  · intro s2 b nst' f' hb hrax2 hm' hn' hf'
    have haok' := AOKf.trans haok hm' hn' hf'
    simp only [CrCells, StoreCells2, G1]
    rw [← h15s]
    cases b
    · have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
      have hans : ans x.h = some false := by
        rw [hans2, rest2_eq, show ans (kid2 v) = some false from hb]; rfl
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      exact cr_ret1 (nst := nst') (f := f') (b := false) (by lia)
        (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept
        haok' hans hr0 (hmem1 nst' f' m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm))
    · have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
      xstep 5
      all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      · have h8 := htn' 8 (by decide) (by assumption)
        have hlet : isLet v = false := by rw [isLet_eq]; simp [h8]
        xcut (.mark v nst' f')
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok'⟩
          rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, ConLecheX86.Prove.F9.Lp.andA_true, hlet]; rfl
        · exact hmem1 nst' f' m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm)
      · have h8 := htk' 8 (by decide) (by assumption)
        have hlet : isLet v = true := by rw [isLet_eq, h8]; rfl
        obtain ⟨hk3r, hk3lt, hkv3⟩ := kid3_read hwf har hv hlet
        have hw4 := words_let hlet
        have hh3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat + 6 < x.img.us.length := by
          rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = x.h from hnd]; simp only [Handle] at *; lia
        xrun hk
        rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = x.h from hnd, hk3r]
        refine wpS_callCr (y := { x with h := kid3 v }) (nst := nst') (fu := f') (F := G1 R ra t s) (by xtgt) hc ?_
          h14s h15s h12s ?_ hok hrep hkv3 hhs hspec hm' hlo (by lia) hk3lt hsacc0 heacc
          hrH hrL hwN hneed harea hal0 rfl ?_ ?_ ?_
        · simp only [CrCells, StoreCells2, G1]
          rw [← h15s]
          xent
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid3 v))).toNat = kid3 v
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hk3lt hh32 ⊢; lia
        · intro s3 b2 nst'' f'' hb2 hrax3 hm'' hn'' hf''
          have haok'' := AOKf.trans haok' hm'' hn'' hf''
          simp only [CrCells, StoreCells2, G1]
          rw [← h15s]
          cases b2
          · have hr0 : s3.regs.rax.toBitVec = 0#64 := hrax3
            have hans : ans x.h = some false := by
              rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, ConLecheX86.Prove.F9.Lp.andA_true, hlet]
              exact hb2
            xrun hk
            all_goals try (exfalso; have h : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
                           rw [hr0] at h; exact absurd h (by decide))
            xend
            exact cr_ret1 (nst := nst'') (f := f'') (b := false) (by lia)
              (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx1, rfl, h121, h131, h141, h151⟩
              hkept haok'' hans hr0
              (hmem1 nst'' f'' m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm))
          · have hr1 : s3.regs.rax.toBitVec = 1#64 := hrax3
            xrun hk
            all_goals try (exfalso; have h : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
                           rw [hr1] at h; exact absurd h (by decide))
            xcut (.mark v nst'' f'')
            · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok''⟩
              rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, ConLecheX86.Prove.F9.Lp.andA_true, hlet]
              exact hb2
            · exact hmem1 nst'' f'' m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm)
        · intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 h141 h151 hkept, hg.2⟩, anyG1 hm'⟩)))
        · intro st h
          exact Runs.done (Or.inl (Or.inr ⟨h.1, h.2.1.trans h141, h.2.2.1.trans h151, h.2.2.2.1, Kept.intro,
            Satisfies.mono (whole_G1 haok' hrs (by lia) R) h.2.2.2.2⟩))
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 h141 h151 hkept, hg.2⟩, anyG1 hm'⟩)))
  · intro st h
    exact Runs.done (Or.inl (Or.inr ⟨h.1, h.2.1.trans h141, h.2.2.1.trans h151, h.2.2.2.1, Kept.intro,
      Satisfies.mono (whole_G1 haok hrs (by lia) R) h.2.2.2.2⟩))

end ConLecheX86.F2.Prove.F9.Cr
