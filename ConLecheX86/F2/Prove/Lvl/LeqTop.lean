import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.Prove.Lvl.LeqTop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq split88 slot_off llqBase lo32w hi32w SlotTrue)
open ConLecheX86.Hand.Prove.Lvl.LlqSlot

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k split56 frame56 tagIs16 tagNot16 r13_zero r13_dec
  ztoNat)

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
theorem tag8L {us : List (BitVec 32)} {r : BitVec 64} {h c : Nat} (hr : r.toNat = h)
    (ht : fld (hdrAt us h) 0 8 = c) :
    BitVec.setWidth 8 (us.getD r.toNat 0#32) = BitVec.ofNat 8 c := by
  rw [hr]
  have h1 := tag32u us h
  rw [ht] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
  lia

omit [XHost] in
/-- A handle that decodes to a level is at least 1. -/
theorem one_le_of_decodeL {st : Store} (hwf : st.WF) {h : Nat} (hd : (st.decodeL h).isSome) : 1 ≤ h := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hd
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Lvl.LvlC.isL_of_decodeL hl
  exact (ConLecheX86.Prove.Store.handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).1

omit [XHost] in
/-- The probe's key word (`movl %esi, %eax; shlq $32, %rax; orq %rdi, %rax`) is the entry's key word when `rdi` is
below `2^32`. -/
theorem keyA_eq {t : MachineData} (hd : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec) <<< 32) ||| t.regs.rdi.toBitVec = keyW t := by
  have h : BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec) = t.regs.rdi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    lia
  unfold keyW
  rw [h]

/-- `slotA` from the probe's form (`leaq (%rdx,%rcx)` with the fuel zero-extended in `rcx`). -/
theorem slotA_eqB (t : MachineData) :
    t.regs.r14.toBitVec + ((((((t.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rcx.toBitVec)) <<< 20) ^^^
      keyW t) * 11400714819323198485#64) >>> 40) &&& 18446744073709551584#64) + 520093696#64 = slotA t := by
  rw [BitVec.add_comm t.regs.rdx.toBitVec]
  exact slotA_eq t

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (n : Nat) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V n x R ra t).Region ((leqBelow V n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hv, hl, hlo, -, ⟨hl1, hl2, hfu⟩, hfn⟩, ⟨hacc, hvacc, hsa⟩, hstk, hdi,
    hsi, hdx, hcx⟩ := hpre
  have hsaved' := hsaved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcs : cSlack = 331776 := rfl
  have hrS : RdOK (s.regs.r14.toBitVec + 56#64) 8 := (RdOK.of_wr hacc.1).sub 56 8 (by lia)
  have hq := HasLlq.len hv
  have hqrd := HasLlq.rd hvacc
  have hqwr := HasLlq.wr hvacc
  simp only [leqBelow, lvC, LCells, StoreCells2, MachineData.noMem]
  rw [← h14, ← h15, ← hsp, HasLlq.cells (V := V) s.regs.r14.toBitVec x.vi]
  xstep 2
  xstep 1
  · xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm⟩
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have ⟨hr88, hw88⟩ := StackArea.guard (slack := 88) hsa (by lia)
    rw [split88 (by lia)]
    obtain ⟨hd32, hdd⟩ := hl1
    obtain ⟨hs32, hsd⟩ := hl2
    have hkey := keyA_eq (t := s) hd32
    xstep 12
    rw [hkey]
    rw [slotA_eqB]
    obtain ⟨hO32, hOlt⟩ := slotO_off s
    have hO8 : (slotO s).toNat % 8 = 0 := by lia
    have hOq : (slotO s).toNat / 8 + 4 ≤ (HasLlq.q x.vi).length := by lia
    have hA := slotA_split s
    have hsW : WrOK (slotA s) 32 := hqwr.within (by rw [hA, bv_add_sub_cancel_left]; lia)
    have hsR : RdOK (slotA s) 32 := RdOK.of_wr hsW
    rw [slot_split (llqBase s.regs.r14.toBitVec) (slotO s) (slotA s) _ hA hO8 hOq]
    have hL4 : (slot4 (HasLlq.q x.vi) ((slotO s).toNat / 8)).length = 4 := rfl
    clear hA
    have zd := ztoNat s.regs.rdi.toBitVec
    have zs := ztoNat s.regs.rsi.toBitVec
    have zc := ztoNat s.regs.rcx.toBitVec
    xrun hk
    ·
      rename_i hw0 hw1 hw2
      xend
      have hj4 : (slotO s).toNat / 8 = 4 * ((slotO s).toNat / 32) := by lia
      have hhit := HasLlq.hit (V := V) hv (i := (slotO s).toNat / 32) (by lia)
      rw [← hj4] at hhit
      rw [slot4_get0] at hw0
      rw [slot4_get1] at hw1
      rw [slot4_get2] at hw2
      have hw0' : (HasLlq.q x.vi).getD ((slotO s).toNat / 8) 0#64 = keyW s := hw0
      have hw1' : (HasLlq.q x.vi).getD ((slotO s).toNat / 8 + 1) 0#64 = s.regs.rdx.toBitVec := hw1
      have hw2' : BitVec.setWidth 32 ((HasLlq.q x.vi).getD ((slotO s).toNat / 8 + 2) 0#64) =
          BitVec.setWidth 32 s.regs.rcx.toBitVec := hw2
      have hne : keyW s ≠ 0#64 := by
        intro h0
        have h1 := congrArg BitVec.toNat h0
        have h2 := key_toNat s.regs.rsi.toBitVec s.regs.rdi.toBitVec
        have h3 := one_le_of_decodeL hok.wf2.toWF hdd
        simp only [keyW] at h1
        rw [h2, BitVec.toNat_zero] at h1
        lia
      obtain ⟨v, hrun, hcode⟩ := hhit (by rw [hw0']; exact hne) x.σ rfl hl
      rw [hw0', hw1'] at hrun
      have e1 : (lo32w (keyW s)).toNat = s.regs.rdi.toBitVec.toNat := by
        unfold lo32w keyW; rw [key_lo, Nat.mod_eq_of_lt hd32]
      have e2 : (hi32w (keyW s)).toNat = s.regs.rsi.toBitVec.toNat := by
        unfold hi32w keyW; rw [key_hi, Nat.mod_eq_of_lt hs32]
      have e3 : (lo32w ((HasLlq.q x.vi).getD ((slotO s).toNat / 8 + 2) 0#64)).toNat =
          s.regs.rcx.toBitVec.toNat % 2 ^ 32 := by
        unfold lo32w; rw [hw2', BitVec.toNat_setWidth]
      rw [e1, e2, e3] at hrun
      refine exit_ret (n := n) (R := R) (ra := ra) x.σ x.img x.vi ?_ (by exact hdf) (by exact hsaved') (by exact hkept)
        ⟨v, ?_, ?_, LPost.refl hok hv (by rw [← h14]; exact hvacc) hl⟩ ?_
      · first | rfl | (rw [hsp]) | (rw [← hsp])
      · show leqCoreLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
          t.regs.rdx.toBitVec.toInt x.σ = _
        rw [← hcx, ← hdi, ← hsi, ← hdx]; exact hrun
      · rw [slot4_get2, ztoNat, hcode]
        unfold hi32w
        rw [BitVec.toNat_setWidth]
      · simp only [LCells, StoreCells2, HasLlq.cells (V := V)]
        rw [← hsp, ← h14, ← h15, split88 (by lia)]
        rw [slot_split (llqBase s.regs.r14.toBitVec) (slotO s) (slotA s) _ (slotA_split s) hO8 hOq]
        xsep hm
    · xcut (.top x.σ x.img x.vi)
      · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hlo, by rw [← hsp]; exact hg, by rw [← hsp]; exact hsa, hr88, hw88,
            by rw [← hdi]; exact hd32, by rw [← hsi]; exact hs32, hok.wf2.toWF, hl⟩,
          ⟨LPost.refl hok hv (by rw [← h14]; exact hvacc) hl, by rw [← h14, ← h15]; exact hacc⟩,
          ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · first | (rw [hsp]; done) | (rw [← hsp]; done) | (rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · rw [toNat_sub_k (by lia)]; lia
        · show _ ≤ t.regs.rcx.toBitVec.toNat % 2 ^ 32
          rw [zc, ← hcx]; lia
        · show t.regs.rcx.toBitVec.toNat % 2 ^ 32 < n
          rw [← hcx]; exact hfn
        · rw [zd, Nat.mod_eq_of_lt hd32]; exact hd32
        · rw [zd, Nat.mod_eq_of_lt hd32]; exact hdd
        · rw [zs, Nat.mod_eq_of_lt hs32]; exact hs32
        · rw [zs, Nat.mod_eq_of_lt hs32]; exact hsd
        · rw [zc]; lia
        · show leqCoreLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
            t.regs.rdx.toBitVec.toInt x.σ = _
          rw [zc, zd, zs, Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt hs32, ← hcx, ← hdi, ← hsi, ← hdx]
      · simp only [CM, KM, fuW, keyW, LCells, StoreCells2, HasLlq.cells (V := V)]
        rw [← slotA_congr h14 hcx hdx hsi hdi]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15, ← hcx, ← hdx, ← hsi, ← hdi]
        rw [slot_split (llqBase s.regs.r14.toBitVec) (slotO s) (slotA s) _ (slotA_split s) hO8 hOq]
        xnormt
        xsep hm
      · rw [zc]; lia
    · xcut (.top x.σ x.img x.vi)
      · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hlo, by rw [← hsp]; exact hg, by rw [← hsp]; exact hsa, hr88, hw88,
            by rw [← hdi]; exact hd32, by rw [← hsi]; exact hs32, hok.wf2.toWF, hl⟩,
          ⟨LPost.refl hok hv (by rw [← h14]; exact hvacc) hl, by rw [← h14, ← h15]; exact hacc⟩,
          ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · first | (rw [hsp]; done) | (rw [← hsp]; done) | (rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · rw [toNat_sub_k (by lia)]; lia
        · show _ ≤ t.regs.rcx.toBitVec.toNat % 2 ^ 32
          rw [zc, ← hcx]; lia
        · show t.regs.rcx.toBitVec.toNat % 2 ^ 32 < n
          rw [← hcx]; exact hfn
        · rw [zd, Nat.mod_eq_of_lt hd32]; exact hd32
        · rw [zd, Nat.mod_eq_of_lt hd32]; exact hdd
        · rw [zs, Nat.mod_eq_of_lt hs32]; exact hs32
        · rw [zs, Nat.mod_eq_of_lt hs32]; exact hsd
        · rw [zc]; lia
        · show leqCoreLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
            t.regs.rdx.toBitVec.toInt x.σ = _
          rw [zc, zd, zs, Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt hs32, ← hcx, ← hdi, ← hsi, ← hdx]
      · simp only [CM, KM, fuW, keyW, LCells, StoreCells2, HasLlq.cells (V := V)]
        rw [← slotA_congr h14 hcx hdx hsi hdi]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15, ← hcx, ← hdx, ← hsi, ← hdi]
        rw [slot_split (llqBase s.regs.r14.toBitVec) (slotO s) (slotA s) _ (slotA_split s) hO8 hOq]
        xnormt
        xsep hm
      · rw [zc]; lia
    · xcut (.top x.σ x.img x.vi)
      · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hlo, by rw [← hsp]; exact hg, by rw [← hsp]; exact hsa, hr88, hw88,
            by rw [← hdi]; exact hd32, by rw [← hsi]; exact hs32, hok.wf2.toWF, hl⟩,
          ⟨LPost.refl hok hv (by rw [← h14]; exact hvacc) hl, by rw [← h14, ← h15]; exact hacc⟩,
          ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · first | (rw [hsp]; done) | (rw [← hsp]; done) | (rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · rw [toNat_sub_k (by lia)]; lia
        · show _ ≤ t.regs.rcx.toBitVec.toNat % 2 ^ 32
          rw [zc, ← hcx]; lia
        · show t.regs.rcx.toBitVec.toNat % 2 ^ 32 < n
          rw [← hcx]; exact hfn
        · rw [zd, Nat.mod_eq_of_lt hd32]; exact hd32
        · rw [zd, Nat.mod_eq_of_lt hd32]; exact hdd
        · rw [zs, Nat.mod_eq_of_lt hs32]; exact hs32
        · rw [zs, Nat.mod_eq_of_lt hs32]; exact hsd
        · rw [zc]; lia
        · show leqCoreLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
            t.regs.rdx.toBitVec.toInt x.σ = _
          rw [zc, zd, zs, Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt hs32, ← hcx, ← hdi, ← hsi, ← hdx]
      · simp only [CM, KM, fuW, keyW, LCells, StoreCells2, HasLlq.cells (V := V)]
        rw [← slotA_congr h14 hcx hdx hsi hdi]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15, ← hcx, ← hdx, ← hsi, ← hdi]
        rw [slot_split (llqBase s.regs.r14.toBitVec) (slotO s) (slotA s) _ (slotA_split s) hO8 hOq]
        xnormt
        xsep hm
      · rw [zc]; lia

set_option maxHeartbeats 4000000 in
theorem r_top {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V n x R ra t).Region ((leqBelow V n).Outcome 0 x R ra t) (.top σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, hM⟩ := hpre
  have hfr' := hfr
  have hst' := hst
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := hfr
  obtain ⟨hpost, hacc⟩ := hst
  obtain ⟨hf, hfn, ⟨hl32, hld⟩, ⟨hr32, hrdd⟩, hbig⟩ := hlp
  have hok := hpost.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hacc.2.1
  obtain ⟨ll, hll⟩ := Option.isSome_iff_exists.1 hld
  obtain ⟨vl, hvl'⟩ := isL_of_decodeL hll
  obtain ⟨lr, hlr⟩ := Option.isSome_iff_exists.1 hrdd
  obtain ⟨vr, hvr'⟩ := isL_of_decodeL hlr
  obtain ⟨hlenl, htagl, -⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hvl'
  obtain ⟨hlenr, htagr, -⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hvr'
  have hjl : s.regs.rbx.toBitVec.toNat < img.us.length := by lia
  have hjr : s.regs.rbp.toBitVec.toNat < img.us.length := by lia
  have hXl := tag8L (us := img.us) rfl htagl
  have hXr := tag8L (us := img.us) rfl htagr
  have h13 : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by
    have : fuel0 t < 2 ^ 32 := Nat.mod_lt _ (by decide)
    lia
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["lvl_leq_core__none", "lvl_leq_core__true", "lvl_leq_core__false", "lvl_leq_core__out"]
  ·
    rename_i _ hz
    have hz' : s.regs.r13.toBitVec.toNat = 0 := r13_zero h13 hz
    intro mm hmm
    refine none_runs hk _ hfr' hst' ?_ ?_
    · rw [hM, hz']; exact leqCore_zero _ _ _ _
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; exact hmm
  ·
    rename_i _ hne h16 _ hms
    rw [hXl] at h16
    have e := tagIs16 h16; subst e
    have hd := BitVec.toInt_nonneg_of_msb_false hms
    have hdec := r13_dec h13 hne
    intro mm hmm
    refine true_runs hk _ hfr' hst' ?_ ?_
    · rw [hM, ← hdec]; exact leqCore_zl _ _ _ _ _ hvl' hvr' hd
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; exact hmm
  ·
    rename_i _ hne hn1 hn2
    rw [hXl] at hn1; rw [hXr] at hn2
    have hv0 := tagNot16 hn1
    have hr0 := tagNot16 hn2
    have hdec := r13_dec h13 hne
    xcut (.rest (rcase vl vr) σ img vi)
    · refine ⟨hfr', hst', ⟨by dsimp only; lia, hfn, ⟨hl32, hld⟩, ⟨hr32, hrdd⟩, by dsimp only; lia⟩, vl, vr, hvl', hvr',
        fun h => hv0 h.1, fun h => hr0 h.1, rfl, ?_⟩
      rw [hM, ← hdec]; exact leqCore_rest _ _ _ _ _ hvl' hvr' (fun h => hv0 h.1) (fun h => hr0 h.1)
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    rename_i _ hne hn1 h16 _ hms
    rw [hXr] at h16
    have e := tagIs16 h16; subst e
    have hd := BitVec.toInt_neg_of_msb_true hms
    have hdec := r13_dec h13 hne
    intro mm hmm
    refine false_runs hk _ hfr' hst' ?_ ?_
    · rw [hM, ← hdec]; exact leqCore_zr _ _ _ _ _ hvl' hvr' hd
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; exact hmm
  ·
    rename_i _ hne hn1 h16 _ hms
    rw [hXl] at hn1; rw [hXr] at h16
    have hv0 := tagNot16 hn1
    have e := tagIs16 h16; subst e
    have hd := BitVec.toInt_nonneg_of_msb_false hms
    have hdec := r13_dec h13 hne
    xcut (.rest (rcase vl .zero) σ img vi)
    · refine ⟨hfr', hst', ⟨by dsimp only; lia, hfn, ⟨hl32, hld⟩, ⟨hr32, hrdd⟩, by dsimp only; lia⟩, vl, .zero, hvl', hvr',
        fun h => hv0 h.1, fun h => absurd h.2 (by lia), rfl, ?_⟩
      rw [hM, ← hdec]
      exact leqCore_rest _ _ _ _ _ hvl' hvr' (fun h => hv0 h.1) (fun h => absurd h.2 (by lia))
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    rename_i _ hne h16 _ hms hn2
    rw [hXl] at h16; rw [hXr] at hn2
    have e := tagIs16 h16; subst e
    have hr0 := tagNot16 hn2
    have hd := BitVec.toInt_neg_of_msb_true hms
    have hdec := r13_dec h13 hne
    xcut (.rest (rcase .zero vr) σ img vi)
    · refine ⟨hfr', hst', ⟨by dsimp only; lia, hfn, ⟨hl32, hld⟩, ⟨hr32, hrdd⟩, by dsimp only; lia⟩, .zero, vr, hvl', hvr',
        fun h => absurd h.2 (by lia), fun h => hr0 h.1, rfl, ?_⟩
      rw [hM, ← hdec]
      exact leqCore_rest _ _ _ _ _ hvl' hvr' (fun h => absurd h.2 (by lia)) (fun h => hr0 h.1)
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    rename_i _ hne h16 _ hms h16' _ hms'
    rw [hXl] at h16; rw [hXr] at h16'
    have e := tagIs16 h16; subst e
    have e' := tagIs16 h16'; subst e'
    have hd := BitVec.toInt_neg_of_msb_true hms
    have hdec := r13_dec h13 hne
    intro mm hmm
    refine false_runs hk _ hfr' hst' ?_ ?_
    · rw [hM, ← hdec]; exact leqCore_zr _ _ _ _ _ hvl' hvr' hd
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; exact hmm
  ·
    rename_i _ _ _ _ hms _ _ hms'
    rw [hms] at hms'; exact absurd hms' (by decide)

end ConLecheX86.F2.Prove.Lvl.Leq
