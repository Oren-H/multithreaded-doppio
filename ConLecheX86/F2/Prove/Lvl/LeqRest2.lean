import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.LCall
import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k split56 frame56 rest2_dec_max rest2_larg_ext
  rest2_ocode_one rest2_ocode_zero rest2_ocode_lt rest2_zx rest2_eax)

variable [XHost]

/-! ## `.rest .ml`: the left level a `max` -/

set_option maxHeartbeats 4000000 in
theorem r_rest_ml {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .ml σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, -, -, hc, hM⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩ := hfr
  obtain ⟨hP, hacc⟩ := hst
  obtain ⟨hf1, hfn, hlb, hrb, hd63⟩ := hlp
  obtain ⟨a, b, rfl, hvr1⟩ : ∃ a b, vl = .max a b ∧ ∀ c, vr ≠ .succ c := by
    revert hc; cases vl <;> cases vr <;> simp [rcase]
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hacc.2.1
  obtain ⟨hlenl, htagl, hfol, hl32⟩ := lnodeI hok hvl
  obtain ⟨hlenr, htagr, -, hr32⟩ := lnodeI hok hvr
  replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 18 := htagl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfol
  obtain ⟨ha, hb, hda, hdb⟩ := rest2_dec_max hvl hlb.2
  have hjl : s.regs.rbx.toBitVec.toNat < img.us.length := by lia
  have hjr : s.regs.rbp.toBitVec.toNat < img.us.length := by lia
  have hXl := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
  have hXr := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr (by cases vr <;> simp [tagOf])
  have n16 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 16; have n17 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 17; have n20 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 20
  have nr17 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXr 17 (by
    cases vr with
    | succ c => exact absurd rfl (hvr1 c)
    | _ => exact ⟨by simp [tagOf], by simp [tagOf], by decide⟩)
  have hcs : cSlack = 331776 := rfl
  have hlo' : x.lo.toNat + 331776 ≤ x.lim.toNat := hcs ▸ hlim
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h8 := hsa.2.1
    have hl2 := hlimt
    rw [hsp] at hl2 h8 ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hl2 h8 ⊢; lia
  have hf32 : fuel0 t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hadi := (ConLecheX86.F2.Prove.Lvl.Zeroness.kids_units hfol (by lia) (by lia)).1
  have h64 := StackArea.below (n := 96) hsa (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h64
  have e_di : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := hadi
  have e_si : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = s.regs.rbp.toBitVec.toNat := by
    rw [rest2_zx]; have := hrb.1; lia
  have e_cx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat % 2 ^ 32 =
      s.regs.r13.toBitVec.toNat := by
    rw [rest2_zx]; lia
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
  obtain ⟨rl0, al0⟩ := hU.tag s.regs.rbx.toBitVec (by lia)
  obtain ⟨rr0, ar0⟩ := hU.tag s.regs.rbp.toBitVec (by lia)
  obtain ⟨rl2, al2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl (by lia)
  xrun hk
  refine wpS_callL (F := ?F) X86WP.tgt_label hrec ⟨σ, img, vi, x.lo, x.lim⟩ ?hmem hok hvok hls hlim ?hneed
    ?hargs ?hacc ?hvacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [LAt, LCells, StoreCells2]
    xent
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hargs =>
    simp only [LArg, fuel0, callEntry, Reg64s.get64, Reg64s.set64, e_di, e_si, e_cx]
    exact ⟨⟨⟨by lia, hda⟩, ⟨hrb.1, hrb.2⟩, by lia⟩, by lia⟩
  case hacc => exact hacc
  case hvacc => exact hva
  case harea => exact h64
  case hal => exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s' σ1 img1 vi1 v hrun hres hpost
    simp only [callEntry, Reg64s.get64, Reg64s.set64, e_di, e_si, e_cx] at hrun
    simp only [afterCall] at hres
    have hP1 : LPost V s.regs.r14.toBitVec σ σ1 img img1 vi1 := hpost
    have hacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := hP1.acc hacc
    have hP1' : LPost V t.regs.r14.toBitVec σ σ1 img img1 vi1 := by rw [← h14]; exact hP1
    have hPt : LPost V t.regs.r14.toBitVec x.σ σ1 x.img img1 vi1 := hP.trans hP1'
    have hst1 : St x t σ1 img1 vi1 := ⟨hPt, by rw [← h14, ← h15]; exact hacc1⟩
    have hM1 := hM
    rw [rest_ml _ _ _ _ a b vr hvr1, rm_bind_ok hrun] at hM1
    have hrB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := hacc1.2.1
    obtain ⟨hlen1, -, hfo1, -⟩ := lnodeI hP1.imgOK (hP1.ext.viewL? hvl)
    replace hfo1 : u64At img1.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfo1
    have hj1 : s.regs.rbx.toBitVec.toNat < img1.us.length := by lia
    have hbn := (ConLecheX86.F2.Prove.Lvl.Zeroness.kids_units hfo1 (by lia) (by lia)).2
    have hax := rest2_eax hres
    simp only [LAt, LCells, StoreCells2]
    xrun hk stops ["lvl_leq_core__out"]
    ·
      rename_i hne
      have hv : v ≠ some true := by
        rintro rfl
        have h1 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := BitVec.eq_of_toNat_eq (by rw [hax]; rfl)
        rw [h1] at hne; exact absurd hne (by decide)
      have hM2 : M0 x t = .ok (v, σ1) := by
        cases v with
        | none => exact hM1
        | some b' => cases b' with
          | false => exact hM1
          | true => exact absurd rfl hv
      intro m hm
      exact out_runs hk _ ⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩ hst1 hM2 hres
        (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm)
    ·
      rename_i heq
      have hv : v = some true := by
        apply rest2_ocode_one; rw [← hax, heq]; rfl
      subst hv
      have hb32 : b < 2 ^ 32 := Nat.lt_trans hb hlb.1
      have hlb2 : LArg σ (BitVec.setWidth 64 (img1.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) := ⟨by rw [hbn]; exact hb32, by rw [hbn]; exact hdb⟩
      xcut (.top σ1 img1 vi1)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩, hst1, ?_, ?_⟩
        · refine ⟨by dsimp only; lia, hfn, rest2_larg_ext hP1.ext hlb2, rest2_larg_ext hP1.ext hrb,
            by dsimp only; lia⟩
        · rw [hbn]; exact hM1
      · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
      · lia

/-! ## `.rest .rm`: the right level a `max`, the left a parameter or zero -/

set_option maxHeartbeats 4000000 in
theorem r_rest_rm {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest .rm σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, -, -, hc, hM⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩ := hfr
  obtain ⟨hP, hacc⟩ := hst
  obtain ⟨hf1, hfn, hlb, hrb, hd63⟩ := hlp
  obtain ⟨x1, y1, rfl, hvl'⟩ : ∃ x1 y1, vr = .max x1 y1 ∧ (vl = .zero ∨ ∃ p, vl = .param p) := by
    revert hc; cases vl <;> cases vr <;> simp [rcase]
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hacc.2.1
  obtain ⟨hlenr, htagr, hfor, hr32⟩ := lnodeI hok hvr
  replace htagr : fld (hdrAt img.us s.regs.rbp.toBitVec.toNat) 0 8 = 18 := htagr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack x1 y1 := hfor
  obtain ⟨hx1, hy1, hdx1, hdy1⟩ := rest2_dec_max hvr hrb.2
  have hjr : s.regs.rbp.toBitVec.toNat < img.us.length := by lia
  have hXr := tagXu (us := img.us) (j := s.regs.rbp.toBitVec.toNat) htagr
  have m16 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXr 16; have m17 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXr 17; have m19 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXr 19
  have m20 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXr 20
  have hcs : cSlack = 331776 := rfl
  have hlo' : x.lo.toNat + 331776 ≤ x.lim.toNat := hcs ▸ hlim
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h8 := hsa.2.1
    have hl2 := hlimt
    rw [hsp] at hl2 h8 ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hl2 h8 ⊢; lia
  have hf32 : fuel0 t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hxsi := (ConLecheX86.F2.Prove.Lvl.Zeroness.kids_units hfor (by lia) (by lia)).1
  have h64 := StackArea.below (n := 96) hsa (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h64
  have e_di : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = s.regs.rbx.toBitVec.toNat := by
    rw [rest2_zx]; have := hlb.1; lia
  have e_si : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = x1 := hxsi
  have e_cx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat % 2 ^ 32 =
      s.regs.r13.toBitVec.toNat := by
    rw [rest2_zx]; lia
  rcases hvl' with rfl | ⟨p, rfl⟩
  focus
    obtain ⟨hlenl, htagl, -, hl32⟩ := lnodeI hok hvl
    replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := htagl
    have hjl : s.regs.rbx.toBitVec.toNat < img.us.length := by lia
    have hXl := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
    have n17 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 17; have n18 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 18; have n19 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 19
    have n20 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 20
    rw [rest_zm _ _ _ _ x1 y1] at hM
    simp only [CM, LCells, StoreCells2]
    rw [← h14, ← h15]
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rl0, al0⟩ := hU.tag s.regs.rbx.toBitVec (by lia)
    obtain ⟨rr0, ar0⟩ := hU.tag s.regs.rbp.toBitVec (by lia)
    obtain ⟨rr2, ar2⟩ := hU.unit s.regs.rbp.toBitVec 8 2 rfl (by lia)
    xrun hk
  rotate_left
  focus
    obtain ⟨hlenl, htagl, -, hl32⟩ := lnodeI hok hvl
    replace htagl : fld (hdrAt img.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := htagl
    have hjl : s.regs.rbx.toBitVec.toNat < img.us.length := by lia
    have hXl := tagXu (us := img.us) (j := s.regs.rbx.toBitVec.toNat) htagl
    have n16 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 16; have n17 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 17; have n18 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 18
    have n19 := ConLecheX86.Prove.Lvl.Zeroness.tagNe hXl 19
    rw [rest_pm _ _ _ _ p x1 y1] at hM
    simp only [CM, LCells, StoreCells2]
    rw [← h14, ← h15]
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rl0, al0⟩ := hU.tag s.regs.rbx.toBitVec (by lia)
    obtain ⟨rr0, ar0⟩ := hU.tag s.regs.rbp.toBitVec (by lia)
    obtain ⟨rr2, ar2⟩ := hU.unit s.regs.rbp.toBitVec 8 2 rfl (by lia)
    xrun hk
  all_goals
    refine wpS_callL (F := ?F) X86WP.tgt_label hrec ⟨σ, img, vi, x.lo, x.lim⟩ ?hmem hok hvok hls hlim ?hneed
      ?hargs ?hacc ?hvacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [LAt, LCells, StoreCells2]
      xent
    case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hargs =>
      simp only [LArg, fuel0, callEntry, Reg64s.get64, Reg64s.set64, e_di, e_si, e_cx]
      exact ⟨⟨⟨hlb.1, hlb.2⟩, ⟨Nat.lt_trans hx1 hrb.1, hdx1⟩, by lia⟩, by lia⟩
    case hacc => exact hacc
    case hvacc => exact hva
    case harea => exact h64
    case hal => exact hal
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s' σ1 img1 vi1 v hrun hres hpost
      simp only [callEntry, Reg64s.get64, Reg64s.set64, e_di, e_si, e_cx] at hrun
      simp only [afterCall] at hres
      have hP1 : LPost V s.regs.r14.toBitVec σ σ1 img img1 vi1 := hpost
      have hacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := hP1.acc hacc
      have hP1' : LPost V t.regs.r14.toBitVec σ σ1 img img1 vi1 := by rw [← h14]; exact hP1
      have hPt : LPost V t.regs.r14.toBitVec x.σ σ1 x.img img1 vi1 := hP.trans hP1'
      have hst1 : St x t σ1 img1 vi1 := ⟨hPt, by rw [← h14, ← h15]; exact hacc1⟩
      have hM1 := hM
      rw [rm_bind_ok hrun] at hM1
      have hrB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := hacc1.2.1
      obtain ⟨hlen1, -, hfo1, -⟩ := lnodeI hP1.imgOK (hP1.ext.viewL? hvr)
      replace hfo1 : u64At img1.us (s.regs.rbp.toBitVec.toNat + 2) = pack x1 y1 := hfo1
      have hj1 : s.regs.rbp.toBitVec.toNat < img1.us.length := by lia
      have hbn := (ConLecheX86.F2.Prove.Lvl.Zeroness.kids_units hfo1 (by lia) (by lia)).2
      have hax := rest2_eax hres
      simp only [LAt, LCells, StoreCells2]
      xrun hk stops ["lvl_leq_core__out"]
      ·
        rename_i hne
        try simp only [BitVec.and_self] at hne
        have hv : v ≠ some false := by
          rintro rfl
          have h1 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := BitVec.eq_of_toNat_eq (by rw [hax]; rfl)
          rw [h1] at hne; exact absurd hne (by decide)
        have hM2 : M0 x t = .ok (v, σ1) := by
          cases v with
          | none => exact hM1
          | some b' => cases b' with
            | false => exact absurd rfl hv
            | true => exact hM1
        intro m hm
        exact out_runs hk _ ⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩ hst1 hM2 hres
          (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm)
      ·
        rename_i heq
        try simp only [BitVec.and_self] at heq
        have hv : v = some false := by
          apply rest2_ocode_zero; rw [← hax, heq]; rfl
        subst hv
        have hy32 : y1 < 2 ^ 32 := Nat.lt_trans hy1 hrb.1
        have hrb2 : LArg σ (BitVec.setWidth 64 (img1.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) :=
          ⟨by rw [hbn]; exact hy32, by rw [hbn]; exact hdy1⟩
        xcut (.top σ1 img1 vi1)
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩, hst1, ?_, ?_⟩
          · refine ⟨by dsimp only; lia, hfn, rest2_larg_ext hP1.ext hlb, rest2_larg_ext hP1.ext hrb2,
              by dsimp only; lia⟩
          · rw [hbn]; exact hM1
        · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
        · lia

end ConLecheX86.F2.Prove.Lvl.Leq
