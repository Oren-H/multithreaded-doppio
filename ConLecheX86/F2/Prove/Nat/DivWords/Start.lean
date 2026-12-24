import ConLecheX86.F2.Prove.Nat.DivWords.Ends

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod

/-! ## Lists -/

theorem buf_getD (P L : List (BitVec 64)) {i m : Nat} (h : P.length = i) (hm : i ≤ m) : (P ++ L.drop i).getD m 0#64 = L.getD m 0#64 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [getD_right _ _ _ h, getD_dropW]

theorem buf_drop (P L : List (BitVec 64)) {i m : Nat} (h : P.length = i) (hm : i ≤ m) : (P ++ L.drop i).drop m = L.drop m := by
  rw [List.drop_append, h, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop, Nat.add_sub_cancel' hm]

/-- An array with two neighbouring cells apart. -/
theorem words_two (a j : BitVec 64) (ws : List (BitVec 64)) (h : j.toNat + 1 < ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ ws.getD (j.toNat + 1) 0#64) ∗
        ((a + j * 8#64 + 8#64 + 8#64) ↦₆₄* ws.drop (j.toNat + 2)) := by
  have e : ws.drop (j.toNat + 1) = ws.getD (j.toNat + 1) 0#64 :: ws.drop (j.toNat + 2) := by
    rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  rw [ConLecheX86.WordArrays.words_splitB a j ws (by omega), e, X86WP.Heap.pointsToWords64_cons]

/-! ## The first window -/

theorem start_low (x : DivArgs) (h2 : 2 ≤ x.b.length) (hle : x.b.length ≤ x.a.length) :
    dvd x (x.mw - 1) (x.a.drop x.mw ++ [0#64]) = x.a.drop (x.mw - 1) ++ [0#64] := by
  have hm : x.mw = x.a.length - x.b.length + 1 := rfl
  have hj : x.mw - 1 < x.a.length := by omega
  rw [List.drop_eq_getElem_cons hj, Nat.sub_add_cancel (by omega), List.cons_append]
  unfold dvd
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The dividend in the quotient's buffer is the first window with the words below it. -/
theorem start_win [XHost] (x : DivArgs) (h2 : 2 ≤ x.b.length) (hle : x.b.length ≤ x.a.length) :
    (x.pq ↦₆₄* (x.a ++ x.q.drop x.a.length)) =
      Win x (x.mw - 1) (List.replicate (x.a.length - x.mw) 0#64) (low x (x.mw - 1) (x.a.drop x.mw ++ [0#64])) := by
  have hm : x.mw = x.a.length - x.b.length + 1 := rfl
  have hlen : (x.a.drop (x.mw - 1)).length = x.b.length := by rw [List.length_drop]; omega
  unfold Win low above
  rw [start_low x h2 hle, List.take_left' hlen, Nat.sub_self, List.take_zero, List.nil_append]
  conv => lhs; rw [← List.take_append_drop (x.mw - 1) x.a, List.append_assoc]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append, hlen, List.length_take, Nat.min_eq_left (by omega),
    List.take_append_drop]

variable [XHost]

/-! ## The entry -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb⟩, ⟨hra, hrb, hwq, hwr⟩⟩ := hpre
  have hF : Facts x := ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx]; exact toNat_ofNat_lt (by omega)
  simp only [natDivC_eq] at hmem
  rw [natDivC_pre]
  xrun hk
  ·
    rename_i hge h1
    have hge' := ult_false hge
    have hlb : x.b.length = 1 := by
      have := congrArg BitVec.toNat h1; rw [hcn] at this; simpa using this
    have hb0 : (0#64 : BitVec 64).toNat < x.b.length := by simp; omega
    rw [← hdx, ConLecheX86.WordArrays.wordsRO_splitB _ 0#64 x.b hb0]
    xrun hk
    xcut .wLoop
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hdi, hsi, hr8, hr9, hlb, rfl, by omega, ?_⟩
      show (0#64 : BitVec 64).toNat = natOfWords (x.a.drop s.regs.rsi.toBitVec.toNat) % x.B
      rw [hsn, List.drop_of_length_le (Nat.le_refl _)]; simp
    case mem =>
      rw [← wordsRO_split0 _ x.b (by omega), hdx, hsp] at hm
      rw [hsn, Nat.sub_self]
      simp only [wordsOf, List.append_nil, List.take_append_drop]
      exact hm
    case meas => omega
  ·
    rename_i hlt _
    have hlt' := ult_true hlt
    xcut .sLoop
    case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hdi, hsi, hr9, by omega, by simp⟩
    case mem =>
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [hsp] at hm
      exact hm
  ·
    rename_i hge hne _
    have hge' := ult_false hge
    have hne' : x.b.length ≠ 1 := by
      intro h; rw [← hcn] at h
      have : s.regs.rcx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp [this] at hne
    xcut .cLoop
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, by omega, by omega, hdi, hsi, hdx, hcx, hr8, hr9, ?_⟩
      show (0#64 : BitVec 64).toNat < x.a.length
      simp only [BitVec.toNat_ofNat]; omega
    case mem =>
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [hsp] at hm
      exact hm

/-! ## A dividend shorter than the divisor -/

theorem r_sLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) .sLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hdi, hsi, hr9, hlt, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact stk8_ret hstk
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  simp only [BMem, below]
  rw [← hsp, ← hdi, ← hr9]
  xrun hk
  ·
    rename_i hlt'
    have hjl := ult_true hlt'
    rw [hsn] at hjl
    have hlen : s.regs.r10.toBitVec.toNat < (x.a.take s.regs.r10.toBitVec.toNat ++ x.r.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hWl : (x.a.take s.regs.r10.toBitVec.toNat).length = s.regs.r10.toBitVec.toNat := by rw [List.length_take]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hjl, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen,
      Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
    have hi1 := inc_toNat' s.regs.r10.toBitVec (by omega)
    xrun hk
    xcut .sLoop
    case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hdi, hsi, hr9, hlt, by rw [hi1]; omega⟩
    case mem =>
      have hlen' : s.regs.r10.toBitVec.toNat < (x.a.take (s.regs.r10.toBitVec.toNat + 1) ++ x.r.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      simp only [BMem, below]
      rw [hi1, ← hsp, ← hdi, ← hr9, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hjl,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen', take_succ_getD _ hjl, Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl,
        Pilot.new_drop _ _ _ hWl]
      xsep hm
    case meas => rw [hi1]; omega
  ·
    rename_i hge _
    have hjl := ult_false hge
    rw [hsn] at hjl
    have hj' : s.regs.r10.toBitVec.toNat = x.a.length := by omega
    xend
    rw [hj', List.take_of_length_le (Nat.le_refl _), hdi, hr9, hsp] at hm
    refine dw_ret x.q (x.a ++ x.r.drop x.a.length) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show DivResult x 0#64 s.regs.rsi.toBitVec _ _
    rw [hsi]
    exact result_small x hF hlt

/-! ## The copy, and the first window -/

set_option maxHeartbeats 1000000 in
theorem r_cLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) .cLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hdi, hsi, hdx, hcx, hr8, hr9, hjl⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hm0 : x.mw = x.a.length - x.b.length + 1 := rfl
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx]; exact toNat_ofNat_lt (by omega)
  have hlen : s.regs.r11.toBitVec.toNat < (x.a.take s.regs.r11.toBitVec.toNat ++ x.q.drop s.regs.r11.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hWl : (x.a.take s.regs.r11.toBitVec.toNat).length = s.regs.r11.toBitVec.toNat := by rw [List.length_take]; omega
  have hi1 := inc_toNat' s.regs.r11.toBitVec (by omega)
  have hlen' : s.regs.r11.toBitVec.toNat < (x.a.take (s.regs.r11.toBitVec.toNat + 1) ++ x.q.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hr3 : 3 ≤ x.r.length := by omega
  obtain ⟨w0, w1, w2, rt, hr⟩ : ∃ w0 w1 w2 rt, x.r = w0 :: w1 :: w2 :: rt := by
    match h : x.r with
    | [] => rw [h] at hr3; exact absurd hr3 (by decide)
    | [_] => rw [h] at hr3; exact absurd hr3 (by simp)
    | [_, _] => rw [h] at hr3; exact absurd hr3 (by simp)
    | w0 :: w1 :: w2 :: rt => exact ⟨w0, w1, w2, rt, rfl⟩
  simp only [BMem, below]
  rw [← hdi, ← hr8, ← hr9, hr, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_cons,
    ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen,
    Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
  xrun hk
  ·
    rename_i hlt
    have hlt' := ult_true hlt
    rw [hi1, hsn] at hlt'
    xcut .cLoop
    case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hdi, hsi, hdx, hcx, hr8, hr9, by rw [hi1]; exact hlt'⟩
    case mem =>
      simp only [BMem, below]
      rw [hi1, ← hdi, ← hr8, ← hr9, hr, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_cons,
        ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen',
        take_succ_getD _ hjl, Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xnormt
      xsep hm
    case meas => rw [hi1]; omega
  ·
    rename_i hge _
    have hge' := ult_false hge
    rw [hi1, hsn] at hge'
    have hka : s.regs.r11.toBitVec.toNat + 1 = x.a.length := by omega
    have hn11 : s.regs.r11.toBitVec + 1#64 = BitVec.ofNat 64 x.a.length := by
      apply BitVec.eq_of_toNat_eq; rw [hi1, hka, toNat_ofNat_lt (by omega)]
    have hmw : s.regs.rsi.toBitVec - s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 x.mw := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, hsn, hcn, toNat_ofNat_lt (by omega), BitVec.toNat_ofNat]
      omega
    have hj1 : x.mw - 1 + 1 = x.mw := by omega
    xcut (.digit (x.mw - 1) (List.replicate (x.a.length - x.mw) 0#64) (x.a.drop x.mw ++ [0#64]))
    case pre =>
      refine ⟨⟨hsaved, hdf, hkept, hstk, hF, h2, hle, by omega, by rw [hj1]; exact Digits.start hcb (by omega), ?_, ?_, hr9⟩, hsp, ?_⟩
      · show s.regs.rdx.toBitVec + s.regs.rcx.toBitVec * 8#64 = _
        rw [hdx, hcx, ConLecheX86.WordArrays.ofNat_mul8]
      · show s.regs.r8.toBitVec + (s.regs.r11.toBitVec + 1#64) * 8#64 = _
        rw [hr8, hn11, ConLecheX86.WordArrays.ofNat_mul8, endA, winA, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      · show (0#64 : BitVec 64) = _
        have hlen : (x.a.drop (x.mw - 1)).length = x.b.length := by rw [List.length_drop]; omega
        rw [topW, start_low x h2 hle]
        exact (mid_getD' _ _ _ hlen).symm
    case mem =>
      have hbuf : x.a ++ x.q.drop x.a.length = x.a.take (s.regs.r11.toBitVec.toNat + 1) ++ x.q.drop (s.regs.r11.toBitVec.toNat + 1) := by
        rw [hka, List.take_length]
      simp only [DMem, below, Cells]
      rw [hj1, ← start_win x h2 hle, hbuf, ← hdi, ← hr8, ← hr9, hr, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
        ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen',
        take_succ_getD _ hjl, Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      rw [hmw, hcx] at hm
      xnormt
      xsep hm
    case meas =>
      show 2 ^ 130 * (x.mw - 1 + 1) + (2 ^ 130 - 1) < 2 ^ 190 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
      omega

/-! ## The remainder goes to its buffer -/

set_option maxHeartbeats 1000000 in
theorem r_rLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (Q W : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.rLoop Q W) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hd, hr8, hr9, hsi, hdi, hdx, hr10, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hB := strip_B_pos x hb1 hcb
  obtain ⟨hQl, -, -⟩ := hd.done hB
  have hWn := hd.len
  have hm0 : x.mw = x.a.length - x.b.length + 1 := rfl
  have hql := qLast_length hQl hWn h2 hle haq
  have hrl := rLast_length (x := x) (by omega)
  have hrQ : X86WP.RdOK s.regs.r8.toBitVec (8 * x.q.length) := X86WP.RdOK.of_wr (hr8 ▸ hwq)
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hdn : s.regs.rdx.toBitVec.toNat = x.b.length - 1 := by rw [hdx]; exact toNat_ofNat_lt (by omega)
  have hi1 := inc_toNat' s.regs.r11.toBitVec (by omega)
  have hTl : (W.take s.regs.r11.toBitVec.toNat).length = s.regs.r11.toBitVec.toNat := by rw [List.length_take]; omega
  have hT1 : (W.take (s.regs.r11.toBitVec.toNat + 1)).length = s.regs.r11.toBitVec.toNat + 1 := by rw [List.length_take]; omega
  have hv : (qLast x Q W).getD s.regs.r11.toBitVec.toNat 0#64 = W.getD s.regs.r11.toBitVec.toNat 0#64 := by
    rw [qLast, strip_getD_append _ _ (by rw [List.length_take]; omega), getD_takeW _ hj]
  have hlen : s.regs.r11.toBitVec.toNat + 1 < (W.take s.regs.r11.toBitVec.toNat ++ (rLast x).drop s.regs.r11.toBitVec.toNat).length := by
    rw [List.length_append, List.length_drop, hTl, hrl]; omega
  simp only [BMem, below]
  rw [← hr8, ← hr9, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec (qLast x Q W) (by omega), hv, words_two _ s.regs.r11.toBitVec _ hlen,
    List.take_left' hTl, buf_getD _ _ hTl (Nat.le_succ _), buf_drop _ _ hTl (by omega)]
  xrun hk
  ·
    rename_i hlt
    have hlt' := ult_true hlt
    rw [hi1, hdn] at hlt'
    xcut (.rLoop Q W)
    case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hd, hr8, hr9, hsi, hdi, hdx, hr10, by rw [hi1]; exact hlt'⟩
    case mem =>
      have hlen' : s.regs.r11.toBitVec.toNat + 1 < (W.take (s.regs.r11.toBitVec.toNat + 1) ++ (rLast x).drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        rw [List.length_append, List.length_drop, hT1, hrl]; omega
      have hA : (W.take (s.regs.r11.toBitVec.toNat + 1) ++ (rLast x).drop (s.regs.r11.toBitVec.toNat + 1)).take s.regs.r11.toBitVec.toNat =
          W.take s.regs.r11.toBitVec.toNat := by
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      simp only [BMem, below]
      rw [hi1, ← hr8, ← hr9, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec (qLast x Q W) (by omega), hv, words_two _ s.regs.r11.toBitVec _ hlen',
        hA, buf_getD _ _ hT1 (Nat.le_refl _), buf_drop _ _ hT1 (by omega), strip_getD_append _ _ (by omega), getD_takeW _ (Nat.lt_succ_self _)]
      xnormt
      xsep hm
    case meas => rw [hi1]; omega
  ·
    rename_i hge
    have hge' := ult_false hge
    rw [hi1, hdn] at hge'
    have hdj : s.regs.rdx.toBitVec = s.regs.r11.toBitVec + 1#64 := by apply BitVec.eq_of_toNat_eq; rw [hi1, hdn]; omega
    have hea : s.regs.r9.toBitVec + s.regs.r11.toBitVec * 8#64 + 8#64 = s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 := by
      rw [hdj, BitVec.add_mul, BitVec.add_assoc]; rfl
    rw [hea]
    xrun hk
    xcut (.dLoop Q W)
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hd, hr8, hr9, hsi, hdi, ?_, ?_⟩
      · show s.regs.rdx.toBitVec + 1#64 = _
        apply BitVec.eq_of_toNat_eq; rw [inc_toNat' _ (by omega), hdn, toNat_ofNat_lt (by omega)]; omega
      · show (0#64 : BitVec 64).toNat < x.mw
        simp only [BitVec.toNat_ofNat]; omega
    case mem =>
      have hlen' : s.regs.r11.toBitVec.toNat + 1 < (W ++ (rLast x).drop x.b.length).length := by
        rw [List.length_append, List.length_drop, hWn, hrl]; omega
      have hA : (W ++ (rLast x).drop x.b.length).take s.regs.r11.toBitVec.toNat = W.take s.regs.r11.toBitVec.toNat :=
        List.take_append_of_le_length (by omega)
      simp only [BMem, below, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hr8, ← hr9, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec (qLast x Q W) (by omega), hv, words_two _ s.regs.r11.toBitVec _ hlen',
        hA, buf_drop _ _ hWn (by omega), strip_getD_append _ _ (by omega), strip_getD_append _ _ (by omega)]
      rw [hr10, show x.b.length - 1 = s.regs.r11.toBitVec.toNat + 1 by omega, ← hea] at hm
      xnormt
      xsep hm
    case meas =>
      show 2 ^ 63 + (2 ^ 54 - (0#64 : BitVec 64).toNat) < 2 ^ 63 + 2 ^ 60 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
      simp only [BitVec.toNat_ofNat]; omega

end ConLecheX86.F2.Prove.Nat.DivWords
