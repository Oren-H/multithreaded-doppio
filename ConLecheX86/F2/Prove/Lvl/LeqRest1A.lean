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

set_option maxHeartbeats 4000000 in
/-- **Two parameters**: equal names and `diff ≥ 0` answer true, else false. -/
theorem r_rest_pp {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .pp σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  obtain ⟨a, b, rfl, rfl⟩ := r1_c_pp hc
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, hfol, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, hfor, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := htagl
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 20 := htagr
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a 0 := hfol
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack b 0 := hfor
  have ha := r1_param_lt hld hvl
  have hb := r1_param_lt hrd hvr
  have ha : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := ha
  have hb : @LT.lt Nat instLTNat b s.regs.rbp.toBitVec.toNat := hb
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  have ea := r1_lo (us := img.us) hfol (by omega) (by decide)
  have eb := r1_lo (us := img.us) hfor (by omega) (by decide)
  rw [rest_pp] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (c := 8) (by xent) rfl rfl (by omega))
    fun hW1 => ?_
  have hB1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 := acc_unitR (c := 8) hrdB (by omega) (by decide)
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (c := 8) (by xent) rfl rfl (by omega))
    fun hW2 => ?_
  have hB2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + 8#64) 4 := acc_unitR (c := 8) hrdB (by omega) (by decide)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rw [hX, hY]
  by_cases hab : a = b
  · subst hab
    have heq : img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 =
        img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32 := by
      rw [ea, eb]
    by_cases hd0 : 0 ≤ s.regs.r12.toBitVec.toInt
    · have hm0 := r1_msb_false hd0
      have hdt : decide (s.regs.r12.toBitVec.toInt ≥ 0) = true := decide_eq_true hd0
      rw [beq_self_eq_true, hdt] at hM
      xrun hk stops r1stops
      r1kill hm0
      intro m' hm'
      exact true_runs hk _ hfr hst hM (by simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm')
    · have hm1 := r1_msb_true (by omega : s.regs.r12.toBitVec.toInt < 0)
      have hdf' : decide (s.regs.r12.toBitVec.toInt ≥ 0) = false := decide_eq_false (by omega)
      rw [beq_self_eq_true, hdf'] at hM
      xrun hk stops r1stops
      r1kill hm1
      intro m' hm'
      exact false_runs hk _ hfr hst hM (by simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm')
  · have hne : img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 ≠
        img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32 := by
      rw [ea, eb]; exact r1_ofNat32_ne (by omega) (by omega) hab
    have hbe : (a == b) = false := by simp [hab]
    rw [hbe] at hM
    xrun hk stops r1stops
    intro m' hm'
    exact false_runs hk _ hfr hst hM (by simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm')

set_option maxHeartbeats 4000000 in
/-- **Parameter / zero**: false. -/
theorem r_rest_pz {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .pz σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  obtain ⟨a, rfl, rfl⟩ := r1_c_pz hc
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := htagl
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 16 := htagr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  rw [rest_pz] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rw [hX, hY]
  xrun hk stops r1stops
  intro m' hm'
  exact false_runs hk _ hfr hst hM (by simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm')

set_option maxHeartbeats 4000000 in
/-- **Zero / parameter**: `diff ≥ 0` (the loop head answered that already, so here `diff < 0`: false). -/
theorem r_rest_zp {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .zp σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  obtain ⟨b, rfl, rfl⟩ := r1_c_zp hc
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := htagl
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 20 := htagr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  have hd0 : s.regs.r12.toBitVec.toInt < 0 :=
    Classical.byContradiction fun h => hz1 ⟨rfl, by omega⟩
  have hm1 := r1_msb_true hd0
  have hdf' : decide (s.regs.r12.toBitVec.toInt ≥ 0) = false := decide_eq_false (by omega)
  rw [rest_zp, hdf'] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rw [hX, hY]
  xrun hk stops r1stops
  r1kill hm1
  intro m' hm'
  exact false_runs hk _ hfr hst hM (by simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm')

set_option maxHeartbeats 4000000 in
/-- **A successor on the left**: `l := s`, `diff := diff - 1`, back to the loop head. -/
theorem r_rest_sl {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .sl σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  obtain ⟨c, rfl⟩ := r1_c_sl hc
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, hfol, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, -, -, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 17 := htagl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack c 0 := hfol
  obtain ⟨hcl, hcd⟩ := r1_succ_kid hld hvl
  have hcl : @LT.lt Nat instLTNat c s.regs.rbx.toBitVec.toNat := hcl
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have ec := r1_lo64 (us := img.us) hfol (by omega) (by decide)
  have hsub := r1_sub1 (r := s.regs.r12.toBitVec) (by omega)
  rw [rest_sl] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (c := 8) (by xent) rfl rfl (by omega))
    fun hW1 => ?_
  have hB1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 := acc_unitR (c := 8) hrdB (by omega) (by decide)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rw [hX]
  xrun hk stops r1stops
  xcut (.top σ img vi)
  · refine ⟨hfr, hst, ?_, ?_⟩
    · unfold Lp
      refine ⟨?_, hf2, ?_, ⟨hr32, hrd⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; simp only [LArg, ec]; exact ⟨by omega, hcd⟩
      · dsimp only; rw [hsub]; omega
    · try dsimp only
      rw [ec, hsub]; exact hM
  · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
  · try dsimp only
    omega

set_option maxHeartbeats 4000000 in
/-- **A successor on the right** (none on the left): `r := s`, `diff := diff + 1`, back to the loop head. -/
theorem r_rest_sr {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .sr σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hz1, hz2, hc, hM⟩ := hpre
  obtain ⟨hvls, c, rfl⟩ := r1_c_sr hc
  have hns : ∀ c', vl ≠ .succ c' := by
    intro c' he; subst he; rcases hvls with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  rw [rest_sr _ _ _ _ _ _ hns] at hM
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hslk, hlim, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hpost, hacc⟩ := id hst
  obtain ⟨hf1, hf2, ⟨hl32, hld⟩, ⟨hr32, hrd⟩, hdb⟩ := id hlp
  have hok := hpost.imgOK
  have hlenc := hok.arena.len
  have hcap := hok.wf2.cap_le
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, hfor, hhr⟩ := lnodeI hok hvr
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 17 := htagr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack c 0 := hfor
  obtain ⟨hcr, hcd⟩ := r1_succ_kid hrd hvr
  have hcr : @LT.lt Nat instLTNat c s.regs.rbp.toBitVec.toNat := hcr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  have ec := r1_lo64 (us := img.us) hfor (by omega) (by decide)
  have hadd := r1_add1 (r := s.regs.r12.toBitVec) (by omega)
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := img.us) (by xent) hj) fun hT1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (by xent) hj2) fun hT2 => ?_
  have hA2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := acc_unitR0 hrdB (by omega)
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := img.us) (c := 8) (by xent) rfl rfl (by omega))
    fun hW2 => ?_
  have hB2 : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + 8#64) 4 := acc_unitR (c := 8) hrdB (by omega) (by decide)
  xstep 3
  clear hT1 hA1 hT2 hA2
  rcases hvls with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  all_goals
    have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl (tagL_lt _)
    simp only [tagOf] at hX
    rw [hX, hY]
    xrun hk stops r1stops
    xcut (.top σ img vi)
    · refine ⟨hfr, hst, ?_, ?_⟩
      · unfold Lp
        refine ⟨?_, hf2, ⟨hl32, hld⟩, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only; simp only [LArg, ec]; exact ⟨by omega, hcd⟩
        · dsimp only; rw [hadd]; omega
      · try dsimp only
        rw [ec, hadd]; exact hM
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · try dsimp only
      omega

end ConLecheX86.F2.Prove.Lvl.Leq
