import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Lvl.LeqRest1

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

variable [XHost]

omit [XHost] in
/-- The first field of a level node as a unit (`movl 8(%r15,%rbx,4)`, `cmpl 8(%r15,%rbp,4)`): unit `h + 2`. -/
theorem r1_lo {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD (h + 2) 0#32 = BitVec.ofNat 32 a :=
  (u64At_pack hf ha hb).1

omit [XHost] in
/-- The register a 32-bit load of the first field leaves (`movl 8(%r15,%rbx,4), %ebx`). -/
theorem r1_lo64 {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a :=
  unit_val (u64At_pack hf ha hb).1 ha

omit [XHost] in
theorem r1_tag64 {w : BitVec 32} {c : Nat}
    (hX : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w)) = BitVec.ofNat 64 c := by
  rw [hX]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem tagL_lt (v : NodeL) : tagOf (.l v) < 256 := by cases v <;> simp [tagOf]

/-! ## The shapes of the arms -/

omit [XHost] in
theorem r1_c_pp {vl vr : NodeL} (h : rcase vl vr = .pp) : ∃ a b, vl = .param a ∧ vr = .param b := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_pz {vl vr : NodeL} (h : rcase vl vr = .pz) : ∃ a, vl = .param a ∧ vr = .zero := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_zp {vl vr : NodeL} (h : rcase vl vr = .zp) : ∃ b, vl = .zero ∧ vr = .param b := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_sl {vl vr : NodeL} (h : rcase vl vr = .sl) : ∃ c, vl = .succ c := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_sr {vl vr : NodeL} (h : rcase vl vr = .sr) :
    (vl = .zero ∨ (∃ a, vl = .param a) ∨ (∃ a b, vl = .max a b) ∨ (∃ a b, vl = .imax a b)) ∧
      ∃ c, vr = .succ c := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_ii {vl vr : NodeL} (h : rcase vl vr = .ii) : ∃ a b c d, vl = .imax a b ∧ vr = .imax c d := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_ir {vl vr : NodeL} (h : rcase vl vr = .ir) :
    (vl = .zero ∧ vr = .zero) ∨ (vl = .zero ∧ ∃ x y, vr = .imax x y) ∨
      ((∃ a, vl = .param a) ∧ ∃ x y, vr = .imax x y) ∨ ((∃ a b, vl = .imax a b) ∧ vr = .zero) ∨
      ((∃ a b, vl = .imax a b) ∧ ∃ x, vr = .param x) ∨ ((∃ a b, vl = .imax a b) ∧ ∃ x y, vr = .max x y) := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

/-! ## The regions -/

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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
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
  r1tags hX
  r1tags hY
  have ea := r1_lo (us := img.us) hfol (by omega) (by decide)
  have eb := r1_lo (us := img.us) hfor (by omega) (by decide)
  rw [rest_pp] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := htagl
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 16 := htagr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  r1tags hX
  r1tags hY
  rw [rest_pz] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := htagl
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 20 := htagr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  r1tags hX
  r1tags hY
  have hd0 : s.regs.r12.toBitVec.toInt < 0 :=
    Classical.byContradiction fun h => hz1 ⟨rfl, by omega⟩
  have hm1 := r1_msb_true hd0
  have hdf' : decide (s.regs.r12.toBitVec.toInt ≥ 0) = false := decide_eq_false (by omega)
  rw [rest_zp, hdf'] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
  obtain ⟨hlenl, htagl, hfol, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, -, -, hhr⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 17 := htagl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack c 0 := hfol
  obtain ⟨hcl, hcd⟩ := r1_succ_kid hld hvl
  have hcl : @LT.lt Nat instLTNat c s.regs.rbx.toBitVec.toNat := hcl
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  r1tags hX
  have ec := r1_lo64 (us := img.us) hfol (by omega) (by decide)
  have hsub := r1_sub1 (r := s.regs.r12.toBitVec) (by omega)
  rw [rest_sl] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, hfor, hhr⟩ := lnodeI hok hvr
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 17 := htagr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack c 0 := hfor
  obtain ⟨hcr, hcd⟩ := r1_succ_kid hrd hvr
  have hcr : @LT.lt Nat instLTNat c s.regs.rbp.toBitVec.toNat := hcr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  r1tags hY
  have ec := r1_lo64 (us := img.us) hfor (by omega) (by decide)
  have hadd := r1_add1 (r := s.regs.r12.toBitVec) (by omega)
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  rcases hvls with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  all_goals
    have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl (tagL_lt _)
    simp only [tagOf] at hX
    r1tags hX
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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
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
  r1tags hX
  r1tags hY
  rw [rest_ii] at hM
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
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
      · exact ⟨hfr, hst, hlp, .imax a b, .imax p q, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide),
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
    · exact ⟨hfr, hst, hlp, .imax a b, .imax p q, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide),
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
  have hrdB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
  obtain ⟨hlenl, htagl, -, hhl⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hhr⟩ := lnodeI hok hvr
  have hj : s.regs.rbx.toBitVec.toNat < img.us.length := by omega
  have hj2 : s.regs.rbp.toBitVec.toNat < img.us.length := by omega
  have hX := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl (tagL_lt _)
  have hY := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr (tagL_lt _)
  simp only [CM, LCells, StoreCells2]
  rw [← h15]
  rcases hir with ⟨rfl, rfl⟩ | ⟨rfl, p, q, rfl⟩ | ⟨⟨a, rfl⟩, p, q, rfl⟩ | ⟨⟨a, b, rfl⟩, rfl⟩ |
    ⟨⟨a, b, rfl⟩, p, rfl⟩ | ⟨⟨a, b, rfl⟩, p, q, rfl⟩
  · exfalso
    by_cases hd0 : 0 ≤ s.regs.r12.toBitVec.toInt
    · exact hz1 ⟨rfl, hd0⟩
    · exact hz2 ⟨rfl, by omega⟩
  · simp only [tagOf] at hX hY
    r1tags hX
    r1tags hY
    xrun hk stops r1stops
    xcut (.r1 (icase σ .zero (.imax p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .zero, .imax p q, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide), rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    r1tags hX
    r1tags hY
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.param a) (.imax p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .param a, .imax p q, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide),
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    r1tags hX
    r1tags hY
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) .zero) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .zero, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide), rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    r1tags hX
    r1tags hY
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) (.param p)) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .param p, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide),
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega
  · simp only [tagOf] at hX hY
    r1tags hX
    r1tags hY
    xrun hk stops r1stops
    xcut (.r1 (icase σ (.imax a b) (.max p q)) σ img vi)
    · exact ⟨hfr, hst, hlp, .imax a b, .max p q, hvl, hvr, r1_tag64 hX (by simp only [tagOf]; decide), r1_tag64 hY (by simp only [tagOf]; decide),
        rfl, hM⟩
    · simp only [CM, LCells, StoreCells2]; rw [← h15]; exact hm
    · omega

end ConLecheX86.F2.Prove.Lvl.Leq
