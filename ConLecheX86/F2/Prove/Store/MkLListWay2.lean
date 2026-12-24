import ConLecheX86.F2.Prove.Store.MkLListIn2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_succ left_low4 left_above)

namespace ConLecheX86.F2.Prove.Store.MkLListIn
open_if_ns ConLecheX86.F2.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove
open ConLecheX86.F2.Prove.Store.MkLList (Args Args.v pl withWs getD_set_ne32 getD_set_self32)
open ConLecheX86.F2.Prove.Store.MkLListRO (mkLListCR mkLListCR_pre)
open ConLecheX86.Prove.Store.GenVar (n_le low_eqV low_neV)

set_option linter.unusedSectionVars false

variable [XHost]

namespace Way

omit [XHost] in
/-- The probe goes on to step `d + 1` when slot `d` holds another node: an empty slot lies after it. -/
theorem next_lt {x : Args} (hg : GenOKx x.st x.g) {d : Nat}
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) : d + 1 < x.g.seqLen := by
  refine hg.next_lt (v := x.v) fun e he => ?_
  rcases Nat.lt_or_ge e d with h | h
  · exact (hprev e h).1
  · have : e = d := by omega
    subst this; exact hs

omit [XHost] in
/-- The earlier slots of step `d + 1`. -/
theorem prev_succ {x : Args} {d : Nat}
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) (hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v) :
    ∀ e, e < d + 1 → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v := by
  intro e he
  rcases Nat.lt_or_ge e d with h | h
  · exact hprev e h
  · have : e = d := by omega
    subst this; exact ⟨hs, hnot⟩

omit [XHost] in
theorem and1_toNat (r : BitVec 64) : (r &&& 1#64).toNat = r.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]

omit [XHost] in
/-- The unit of the count, by bytes from the arena's base. -/
theorem off_cnt {B : BitVec 64} {c : Nat} (hc : c < 2 ^ 33) :
    (B + BitVec.ofNat 64 c * 4#64 + 4#64 - B).toNat = 4 * (c + 1) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := B.isLt
  omega

omit [XHost] in
/-- One step more in memory. -/
theorem padL_set (x : Args) (d : Nat) : (padL x d).set (x.img.top + 1) (left (d + 1)) = padL x (d + 1) := by
  simp only [padL, List.set_set]

omit [XHost] in
theorem padL_cnt (x : Args) (d : Nat) (h : x.img.top + 1 < x.img.us.length) :
    (padL x d).getD (x.img.top + 1) 0#32 = left d :=
  getD_set_self32 (by rw [List.length_set]; exact h)

omit [XHost] in
/-- The fold's step as the registers hold it. -/
theorem fold_reg (x w : BitVec 64) : (w + x) * 18446744072069020081#64 ^^^ ((w + x) * 18446744072069020081#64) >>> 32 =
    foldW x w := by
  rw [HCK_lit, BitVec.add_comm]
  rfl

omit [XHost] in
/-- `cmpl $512; ja`: the homes are used up. -/
theorem above_iff {n : Nat} (h16 : n % 8 = 0) (h0 : 0 < n) (h32 : n < 2 ^ 32) :
    (512#32).ult (left n) = decide (528 ≤ n) := by
  unfold BitVec.ult
  exact decide_eq_decide.2 (left_above h16 h0 h32)

end Way

open Way

set_option maxHeartbeats 4000000 in
/-- The next slot: one step more is counted; the offset of slot `d + 1`, or the way to the next home. -/
theorem r_next {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩, hs, hnot⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hS, hB, hA, hL, hP⟩ := hacc'
  have hd1 : d + 1 < x.g.seqLen := next_lt hg hprev hs
  have hd32 : d + 1 < 2 ^ 32 := Nat.lt_trans hd1 hg.seqLen_lt
  have hprev1 := prev_succ hprev hs hnot
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hlen := padL_len x d
  have hlen1 := padL_len x (d + 1)
  have hoff := off_cnt (B := s.regs.r15.toBitVec) (c := x.img.top) (by omega)
  have hw4 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64 + 4#64) 4 :=
    hP.2.off (by have := hok.floor; rw [hoff]; omega) (by rw [hoff]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  have hcnt := padL_cnt x d (by omega)
  have hcnt1 := padL_cnt x (d + 1) (by omega)
  have hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.hs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hsi, BitVec.toNat_ofNat]
    omega
  have hr11n : (s.regs.rsi.toBitVec >>> 1).toNat = np x := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsi]
  have hwx : x.g.lg ≤ 31 := hg.lg_le31
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  ·
    have hz1 : s.regs.rsi.toBitVec >>> 1 = 0#64 := by assumption
    have hnp : np x = 0 := by rw [← hr11n, hz1]; rfl
    have hlo : BitVec.setWidth 8 ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) &&& 7#8 = 0#8 := by
      assumption
    rw [hT, hcnt, left_succ] at hlo
    have h16 : (d + 1) % 8 = 0 := (left_low4 _).1 hlo
    have hab : (512#32).ult ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) = false := by assumption
    rw [hT, hcnt, left_succ, above_iff h16 (by omega) hd32] at hab
    have h56 : d + 1 < 528 := by have := of_decide_eq_false hab; omega
    have hseed := left_seed (n := d + 1) (by omega) h16
    obtain ⟨z, hz⟩ : ∃ z, (s.regs.rsi.toBitVec + BitVec.ofNat 64 (placeOf (d + 1))) * 18446744072069020081#64 = z := ⟨_, rfl⟩
    have hf : z ^^^ z >>> 32 = wfold x (d + 1) 1 := by
      rw [← hz, fold_reg, hrsi]
      exact wfold_one x (d + 1)
    simp only [hT, hcnt, left_succ, padL_set, hseed, hz]
    xcut (.fodd (d + 1))
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        by omega, h16, h56, hd1, hprev1⟩, ?_, ?_⟩
      · show (0#64 : BitVec 64).toNat = np x
        rw [hnp]; rfl
      · rw [hnp]; exact hf
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm]; omega))
  ·
    have hlo : BitVec.setWidth 8 ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) &&& 7#8 = 0#8 := by
      assumption
    rw [hT, hcnt, left_succ] at hlo
    have h16 : (d + 1) % 8 = 0 := (left_low4 _).1 hlo
    have hab : (512#32).ult ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) = false := by assumption
    rw [hT, hcnt, left_succ, above_iff h16 (by omega) hd32] at hab
    have h56 : d + 1 < 528 := by have := of_decide_eq_false hab; omega
    have hseed := left_seed (n := d + 1) (by omega) h16
    obtain ⟨z, hz⟩ : ∃ z, (s.regs.rsi.toBitVec + BitVec.ofNat 64 (placeOf (d + 1))) * 18446744072069020081#64 = z := ⟨_, rfl⟩
    have hf : z ^^^ z >>> 32 = wfold x (d + 1) 1 := by
      rw [← hz, fold_reg, hrsi]
      exact wfold_one x (d + 1)
    simp only [hT, hcnt, left_succ, padL_set, hseed, hz]
    have hnz1 : (s.regs.rsi.toBitVec >>> 1 == 0#64) = false := by assumption
    have hnp : 0 < np x := by
      rcases Nat.eq_zero_or_pos (np x) with h | h
      · have e : s.regs.rsi.toBitVec >>> 1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr11n, h]; rfl)
        rw [e] at hnz1; exact absurd hnz1 (by decide)
      · exact h
    xcut (.two (d + 1) 0)
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        by omega, h16, h56, hd1, hprev1⟩, by first | trivial | rfl, hnp, hf, hr11n⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hlo : BitVec.setWidth 8 ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) &&& 7#8 = 0#8 := by
      assumption
    rw [hT, hcnt, left_succ] at hlo
    have h16 : (d + 1) % 8 = 0 := (left_low4 _).1 hlo
    have hab : (512#32).ult ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) = true := by assumption
    rw [hT, hcnt, left_succ, above_iff h16 (by omega) hd32] at hab
    have h56 : 528 ≤ d + 1 := of_decide_eq_true hab
    have hw1 := hg.on_step hrax (Or.inr h56)
    simp only [hT, hcnt, left_succ, padL_set]
    xcut (.look (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hw1, hd1, hprev1⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hlo : (BitVec.setWidth 8 ((padL x d).getD ((BitVec.ofNat 64 x.img.top).toNat + 1) 0#32 - 1#32) &&& 7#8 ==
        0#8) = false := by assumption
    rw [hT, hcnt, left_succ] at hlo
    have h16 : (d + 1) % 8 ≠ 0 := fun h => by
      rw [(left_low4 _).2 h] at hlo
      exact absurd hlo (by decide)
    have hw1 := hg.on_step hrax (Or.inl h16)
    simp only [hT, hcnt, left_succ, padL_set]
    xcut (.look (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hw1, hd1, hprev1⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- The look at step `d`: the slot's word in `r11`, its low half compared with the hash. -/
theorem r_look {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.look d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hG0 : WrOK x.g.base (8 * x.g.n) := hG
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG0
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  have hi1 : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_neV hlne
    rw [hi1] at hl
    xcut (.chk d)
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, ?_, hl⟩
      rw [hi1]; rfl
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hleq : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hleq
    have hl := low_eqV hleq
    rw [hi1] at hl
    xcut (.tag d)
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, ?_, hl⟩
      rw [hi1]; rfl
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- The fold's end: the next home's offset. -/
theorem r_fall {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.fall d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    h0, h16, h56, hd, hprev⟩, hrax⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hS, hB, hA, hL, hP⟩ := hacc'
  obtain ⟨w, hwe, hw⟩ := wayd_ok hg.lg_ge3 hg.lg_le31 (v := x.v) h0 h16 h56 hrax
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  rw [hwe]
  xcut (.look d)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
      hw, hd, hprev⟩
  · rw [hsp, h14, h15, hdi, hr8] at hm
    simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
    xsep hm
  all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- The odd last handle into the fold. -/
theorem r_fodd {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.fodd d) := by
  xenter hk
  obtain ⟨hW, hrcx, hrax⟩ := hpre
  have hW0 := hW
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    h0, h16, h56, hd, hprev⟩ := hW0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  have hkl := key_len x
  have hnp : np x = x.hs.length / 2 := rfl
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  ·
    have hev : s.regs.rsi.toBitVec &&& 1#64 = 0#64 := by assumption
    have h2 : x.hs.length % 2 = 0 := by
      have e := congrArg BitVec.toNat hev
      rw [and1_toNat, hsi] at e; exact e
    have hfull : s.regs.rax.toBitVec = (wayWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d)) := by
      rw [hrax, show 1 + np x = (genKeyWords x.v).length by omega]
      exact wfold_full x d
    xcut (.fall d)
    · exact ⟨hW, hfull⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hodd : (s.regs.rsi.toBitVec &&& 1#64 == 0#64) = false := by assumption
    have h1 : x.hs.length % 2 = 1 := by
      have e : s.regs.rsi.toBitVec &&& 1#64 ≠ 0#64 := by intro h; rw [h] at hodd; exact absurd hodd (by decide)
      have e2 : (s.regs.rsi.toBitVec &&& 1#64).toNat ≠ 0 := fun h => e (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [and1_toNat, hsi] at e2; omega
    have hb : 2 * s.regs.rcx.toBitVec.toNat < x.hs.length := by rw [hrcx]; omega
    have hRd : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 4 :=
      RdOK.within hrd' (by
        rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hrcx, BitVec.toNat_ofNat]
        omega)
    obtain ⟨z, hz⟩ : ∃ z, (BitVec.setWidth 64 (x.hs.getD (2 * s.regs.rcx.toBitVec.toNat) 0#32) + s.regs.rax.toBitVec) *
        18446744072069020081#64 = z := ⟨_, rfl⟩
    have hfull : z ^^^ z >>> 32 = (wayWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d)) := by
      rw [← hz, fold_reg, hrax, hrcx, ← key_odd x h1, wfold_succ x d (by omega),
        show 1 + np x + 1 = (genKeyWords x.v).length by omega]
      exact wfold_full x d
    rw [w32RO_at s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
      ← ix8_addr s.regs.rdi.toBitVec s.regs.rcx.toBitVec]
    xrunH hk
    simp only [hz]
    xcut (.fall d)
    · exact ⟨hW, hfull⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [w32RO_at t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- Two handles into the fold. -/
theorem r_two {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.two d j) := by
  xenter hk
  obtain ⟨hW, hrcx, hj, hrax, hr11⟩ := hpre
  have hW0 := hW
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    h0, h16, h56, hd, hprev⟩ := hW0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  have hkl := key_len x
  have hnp : np x = x.hs.length / 2 := rfl
  have hb : 2 * s.regs.rcx.toBitVec.toNat + 1 < x.hs.length := by rw [hrcx]; omega
  have hRd : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 :=
    RdOK.within hrd' (by
      rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hrcx, BitVec.toNat_ofNat]
      omega)
  obtain ⟨z, hz⟩ : ∃ z, (u64At x.hs (2 * s.regs.rcx.toBitVec.toNat) + s.regs.rax.toBitVec) * 18446744072069020081#64 = z :=
    ⟨_, rfl⟩
  have hnext : z ^^^ z >>> 32 = wfold x d (1 + j + 1) := by
    rw [← hz, fold_reg, hrax, hrcx, ← key_pair x hj]
    exact wfold_succ x d (by omega)
  have hc1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, hrcx, BitVec.toNat_ofNat]; omega
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  rw [w32RO_pair s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
    ← ix8_addr s.regs.rdi.toBitVec s.regs.rcx.toBitVec]
  xrunH hk
  all_goals simp only [hz]
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r11.toBitVec = true := by assumption
    have hj1 : j + 1 < np x := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; rw [hc1, hr11] at hlt; exact hlt
    xcut (.two d (j + 1))
    · exact ⟨hW, hc1, hj1, by rw [show 1 + (j + 1) = 1 + j + 1 by omega]; exact hnext, hr11⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
        (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
          t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r11.toBitVec = false := by assumption
    have hj1 : j + 1 = np x := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hlt; rw [hc1, hr11] at hlt; omega
    xcut (.fodd d)
    · exact ⟨hW, by rw [← hj1]; exact hc1, by rw [← hj1, show 1 + (j + 1) = 1 + j + 1 by omega]; exact hnext⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
        (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
          t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

end ConLecheX86.F2.Prove.Store.MkLListIn
