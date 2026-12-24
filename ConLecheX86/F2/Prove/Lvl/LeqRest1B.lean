import ConLecheX86.F2.Prove.Lvl.LeqRest1Base
import ConLecheX86.F2.Prove.Store.WordRd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k split56 frame56 r1_succ_kid r1_param_lt r1_imax_kids
  r1_ofNat32_ne r1_pack_ne r1_msb_false r1_msb_true r1_sub1 r1_add1 r1stops)

open ConLecheX86.F2.Prove.Store.WordRd (rd_u32 acc_unitR acc_unitR0)
open ConLecheX86.F2.Prove.Store.FixRun (rd_tagU rd_w1U wpS_rdU)

variable [XHost]

attribute [local irreducible] u64At in
set_option maxHeartbeats 4000000 in
theorem r_rest_ii {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .ii σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  obtain ⟨a, b, p, q, rfl, rfl⟩ := r1_c_ii hc
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, hfol, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, hfor, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 19 := htagl
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 19 := htagr
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfol
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack p q := hfor
  obtain ⟨hal1, hbl1⟩ := r1_imax_kids hld hvl
  obtain ⟨hpr1, hqr1⟩ := r1_imax_kids hrd hvr
  have hal1 : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := hal1
  have hbl1 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := hbl1
  have hpr1 : @LT.lt Nat instLTNat p s.regs.rbp.toBitVec.toNat := hpr1
  have hqr1 : @LT.lt Nat instLTNat q s.regs.rbp.toBitVec.toNat := hqr1
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  rw [rest_ii] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_w1U (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) (by omega)) fun hW1 => ?_
  have hB1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 8 := acc_unitR (c := 8) hrdB (by omega) (by decide)
  refine wpS_rdU (rd_w1U (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) (by omega)) fun hW2 => ?_
  have hB2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + 8#64) 8 := acc_unitR (c := 8) hrdB (by omega) (by decide)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rw [hX, hY]
  by_cases hw : a = p ∧ b = q
  · obtain ⟨hap, hbq⟩ := hw
    have heq : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) =
        u64At img.us (s.regs.rbp.toBitVec.toNat + 2) := by
      rw [hfol, hfor, hap, hbq]
    by_cases hd0 : 0 ≤ s.regs.r12.toBitVec.toInt
    · have hm0 := r1_msb_false hd0
      have hdt : decide (s.regs.r12.toBitVec.toInt ≥ 0) = true := decide_eq_true hd0
      have hcond : (a == p && b == q && decide (s.regs.r12.toBitVec.toInt ≥ 0)) = true := by
        simp only [hap, hbq, beq_self_eq_true, hdt, Bool.and_self]
      rw [if_pos hcond] at hM
      xrun hk stops r1stops
      r1kill hm0
      intro m' hm'
      exact true_runs hk _ hfr hst hM (by simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm')
    · have hm1 := r1_msb_true (by omega : s.regs.r12.toBitVec.toInt < 0)
      have hdf' : decide (s.regs.r12.toBitVec.toInt ≥ 0) = false := decide_eq_false (by omega)
      have hcond : (a == p && b == q && decide (s.regs.r12.toBitVec.toInt ≥ 0)) = false := by
        simp only [hap, hbq, beq_self_eq_true, hdf', Bool.and_false]
      rw [if_neg (by rw [hcond]; decide)] at hM
      xrun hk stops r1stops
      r1kill hm1
      xcut (.r1 (icase σ (.imax a b) (.imax p q)) σ img vi)
      · exact ⟨hfr, hst, hlp, .imax a b, .imax p q, hvl, hvr, rfl, rfl,
          rfl, hM⟩
      · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
      · omega
  · have hne : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) ≠
        u64At img.us (s.regs.rbp.toBitVec.toNat + 2) := by
      rw [hfol, hfor]; exact r1_pack_ne (by omega) (by omega) (by omega) (by omega) hw
    have hne' : (u64At img.us (s.regs.rbx.toBitVec.toNat + 2) == u64At img.us (s.regs.rbp.toBitVec.toNat + 2)) =
        false := beq_eq_false_iff_ne.mpr hne
    have hcond : (a == p && b == q && decide (s.regs.r12.toBitVec.toInt ≥ 0)) = false := by
      cases h1 : (a == p) <;> cases h2 : (b == q) <;> simp_all
    rw [if_neg (by rw [hcond]; decide)] at hM
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) (.imax p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .imax p q, hvl, hvr, rfl, rfl,
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_rest_ir {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .ir σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  have hir := r1_c_ir hc
  rw [rest_ir _ _ _ _ _ _ hir] at hM
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hhr⟩ := lnodeI hok hvr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl (tagL_lt _)
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr (tagL_lt _)
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rcases hir with ⟨rfl, rfl⟩ | ⟨rfl, p, q, rfl⟩ | ⟨⟨a, rfl⟩, p, q, rfl⟩ | ⟨⟨a, b, rfl⟩, rfl⟩ |
    ⟨⟨a, b, rfl⟩, p, rfl⟩ | ⟨⟨a, b, rfl⟩, p, q, rfl⟩
  · exfalso
    by_cases hd0 : 0 ≤ s.regs.r12.toBitVec.toInt
    · exact hz1 ⟨rfl, hd0⟩
    · exact hz2 ⟨rfl, by omega⟩
  · simp only [tagOf] at hX hY
    rw [hX, hY]
    xrun hk stops r1stops
    xcut (.r1 (icase σ .zero (.imax p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .zero, .imax p q, hvl, hvr, rfl, rfl, rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    rw [hX, hY]
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.param a) (.imax p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .param a, .imax p q, hvl, hvr, rfl, rfl,
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    rw [hX, hY]
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) .zero) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .zero, hvl, hvr, rfl, rfl, rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    rw [hX, hY]
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) (.param p)) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .param p, hvl, hvr, rfl, rfl,
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    rw [hX, hY]
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) (.max p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .max p q, hvl, hvr, rfl, rfl,
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega

end ConLecheX86.F2.Prove.Lvl.Leq
