import ConLecheX86.F2.Prove.Nat.DivWords.Cuts
import ConLecheX86.Prove.Nat.DivmodCuts
import ConLecheX86.Prove.Nat.DivmodStrip

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod

/-! ## Lists -/

theorem getD_right (A B : List (BitVec 64)) (i : Nat) {n : Nat} (h : A.length = n) : (A ++ B).getD (n + i) 0#64 = B.getD i 0#64 := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem getD_takeW (l : List (BitVec 64)) {i k : Nat} (h : i < k) : (l.take k).getD i 0#64 = l.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem getD_dropW (l : List (BitVec 64)) (a i : Nat) : (l.drop a).getD i 0#64 = l.getD (a + i) 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **One array, two cells**: `D` is the address `d` words above `a`; the cells are `j` and `j + d`. -/
theorem words_split2 (a D j : BitVec 64) (ws : List (BitVec 64)) {d : Nat} (hD : D = a + BitVec.ofNat 64 (8 * d)) (hd : 1 ≤ d) (hj : j.toNat + d < ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄* (ws.drop (j.toNat + 1)).take (d - 1)) ∗
        ((D + j * 8#64) ↦₆₄ (ws.drop (j.toNat + 1)).getD (d - 1) 0#64) ∗ ((D + j * 8#64 + 8#64) ↦₆₄* (ws.drop (j.toNat + 1)).drop d) := by
  have e : a + j * 8#64 + 8#64 + BitVec.ofNat 64 (d - 1) * 8#64 = D + j * 8#64 := by
    rw [hD, ConLecheX86.WordArrays.ofNat_mul8]
    have : BitVec.ofNat 64 (8 * d) = 8#64 + BitVec.ofNat 64 (8 * (d - 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [this]; ac_rfl
  rw [ConLecheX86.WordArrays.words_splitB a j ws (by omega),
    ConLecheX86.WordArrays.words_split (a + j * 8#64 + 8#64) (ws.drop (j.toNat + 1)) (d - 1) (by rw [List.length_drop]; omega), e, Nat.sub_add_cancel hd]

theorem inc_toNat' (v : BitVec 64) (h : v.toNat < 2 ^ 53) : (v + 1#64).toNat = v.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The return cell may be read. -/
theorem stk8_ret [XHost] {r : BitVec 64} (h : StackAt 8 r) : X86WP.RdOK r 8 := X86WP.RdOK.of_wr h.ret_below

/-! ## The digits' place -/

/-- The quotient has no words above the digits. -/
theorem quot_lt (x : DivArgs) (hcb : Canonical x.b) (h2 : 2 ≤ x.b.length) (hle : x.b.length ≤ x.a.length) : x.A / x.B < 2 ^ (64 * x.mw) := by
  have hB := natOfWords_ge_of_canonical x.b hcb (by intro h; rw [h] at h2; simp at h2)
  have hA := natOfWords_lt x.a
  have hm : x.mw = x.a.length - x.b.length + 1 := rfl
  apply Nat.div_lt_of_lt_mul
  refine Nat.lt_of_lt_of_le hA ?_
  rw [show 64 * x.a.length = 64 * (x.b.length - 1) + 64 * x.mw by omega, Nat.pow_add]
  exact Nat.mul_le_mul_right _ hB

theorem qLast_length {x : DivArgs} {Q W : List (BitVec 64)} (hQ : Q.length = x.a.length) (hW : W.length = x.b.length) (h2 : 2 ≤ x.b.length)
    (hle : x.b.length ≤ x.a.length) (haq : x.a.length ≤ x.q.length) : (qLast x Q W).length = x.q.length := by
  have hm : x.mw = x.a.length - x.b.length + 1 := rfl
  simp only [qLast, List.length_append, List.length_take, List.length_drop]; omega

/-- Behind the digits the quotient's buffer is the caller's. -/
theorem qLast_drop {x : DivArgs} {Q W : List (BitVec 64)} (hQ : Q.length = x.a.length) (hW : W.length = x.b.length) (h2 : 2 ≤ x.b.length)
    (hle : x.b.length ≤ x.a.length) : (qLast x Q W).drop x.a.length = x.q.drop x.a.length := by
  have hm : x.mw = x.a.length - x.b.length + 1 := rfl
  rw [qLast, ← List.append_assoc]
  exact List.drop_left' (by simp only [List.length_append, List.length_take]; omega)

theorem rLast_length {x : DivArgs} (h3 : 3 ≤ x.r.length) : (rLast x).length = x.r.length := by
  simp only [rLast, List.length_cons, List.length_drop]; omega

theorem rLast_drop {x : DivArgs} {n : Nat} (h : 3 ≤ n) : (rLast x).drop n = x.r.drop n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [rLast, List.drop_succ_cons, List.drop_drop]
  congr 1; omega

/-- The buffers behind the digits' move. -/
theorem res_digits [XHost] {x : DivArgs} {Q W : List (BitVec 64)} (hF : Facts x) (h2 : 2 ≤ x.b.length) (hle : x.b.length ≤ x.a.length) (hB : 0 < x.B)
    (hd : Digits x.a x.b 0 Q W) : Res x x.mw (Q.take x.mw ++ (qLast x Q W).drop x.mw) (W ++ (rLast x).drop x.b.length) := by
  obtain ⟨-, -, -, haq, hbr, -, -, -, hcb, -⟩ := hF
  obtain ⟨hQl, hQv, hWv⟩ := hd.done hB
  have hWl := hd.len
  have hm : x.mw = x.a.length - x.b.length + 1 := rfl
  have hql := qLast_length hQl hWl h2 hle haq
  have hrl := rLast_length (x := x) (by omega)
  have htl : (Q.take x.mw).length = x.mw := by rw [List.length_take]; omega
  refine ⟨?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · rw [List.length_append, List.length_drop, htl, hql]; omega
  · rw [List.drop_append, htl, List.drop_of_length_le (by rw [htl]; omega), List.nil_append, List.drop_drop, Nat.add_sub_cancel' (by omega)]
    exact qLast_drop hQl hWl h2 hle
  · rw [List.length_append, List.length_drop, hrl, hWl]; omega
  · rw [List.drop_append, hWl, List.drop_of_length_le (by rw [hWl]; omega), List.nil_append, List.drop_drop, Nat.add_sub_cancel' (by omega)]
    exact rLast_drop (by omega)
  · rw [List.take_left' htl]
    have h := natOfWords_take_drop Q x.mw
    have hq := quot_lt x hcb h2 hle
    rw [hQv] at h
    rcases Nat.eq_zero_or_pos (natOfWords (Q.drop x.mw)) with h0 | h0
    · rw [h0] at h; exact h.symm
    · have := Nat.mul_le_mul_left (2 ^ (64 * x.mw)) h0
      change natOfWords x.a / natOfWords x.b < _ at hq
      omega
  · rw [List.take_left' hWl]; exact hWv

variable [XHost]

/-! ## A divisor of one word -/

set_option maxHeartbeats 1000000 in
theorem r_wLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) .wLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hdi, hsi, hr8, hr9, hlb, hr10, hi, hrem⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  simp only [BMem, below]
  rw [← hdi, ← hr8]
  have hBd := B_one x hlb
  have hBpos : 0 < x.B := strip_B_pos x hb1 hcb
  xrun hk
  ·
    rename_i _ hnz
    have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
    have hpos : 0 < s.regs.rcx.toBitVec.toNat := strip_pos hne
    have hj : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := strip_dec _ hpos
    have hja : (s.regs.rcx.toBitVec - 1#64).toNat < x.a.length := by omega
    have hjq : (s.regs.rcx.toBitVec - 1#64).toNat < x.q.length := by omega
    have hii : s.regs.rcx.toBitVec.toNat = (s.regs.rcx.toBitVec - 1#64).toNat + 1 := by omega
    have hPl : (x.q.take (s.regs.rcx.toBitVec - 1#64).toNat).length = (s.regs.rcx.toBitVec - 1#64).toNat := by
      rw [List.length_take]; omega
    rw [hii, take_succ_append _ _ _ hjq]
    have hlenL : (s.regs.rcx.toBitVec - 1#64).toNat < (x.q.take (s.regs.rcx.toBitVec - 1#64).toNat ++
        (x.q.getD (s.regs.rcx.toBitVec - 1#64).toNat 0#64 ::
          (wordsOf (x.a.length - ((s.regs.rcx.toBitVec - 1#64).toNat + 1))
            (natOfWords (x.a.drop ((s.regs.rcx.toBitVec - 1#64).toNat + 1)) / x.B) ++ x.q.drop x.a.length))).length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rcx.toBitVec - 1#64) x.a hja,
      ConLecheX86.WordArrays.words_splitB _ (s.regs.rcx.toBitVec - 1#64) _ hlenL,
      mid_take' _ _ _ hPl, mid_getD' _ _ _ hPl, mid_drop' _ _ _ hPl]
    xstep 1
    refine X86WP.wpS_divq rfl rfl rfl X86WP.RdM.reg64 ?_ ?_ X86WP.WrM.reg64 X86WP.WrM.reg64 ?_
    · simp only [X86WP.get64_r10]
      rw [hr10]; intro h; have h' := hBpos; rw [hBd, h] at h'; simp at h'
    · have key : s.regs.rdx.toBitVec.toNat < s.regs.r10.toBitVec.toNat := by
        rw [hr10, ← hBd, hrem]; exact Nat.mod_lt _ hBpos
      simp only [X86WP.get_low64, X86WP.get64_rdx, X86WP.get64_rax, X86WP.get64_r10]
      rw [Nat.mul_comm (2 ^ 64)]
      exact divw_digit_lt _ key
    intro st
    xrun hk
    rw [hii] at hrem hi
    xcut .wLoop
    case meas =>
      show 2 ^ 62 + (s.regs.rcx.toBitVec - 1#64).toNat < 2 ^ 62 + ((s.regs.rcx.toBitVec - 1#64).toNat + 1)
      omega
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hdi, hsi, hr8, hr9, hlb, hr10, by omega, ?_⟩
      have hBlt : x.B < 2 ^ 64 := by rw [hBd]; exact (x.b.getD 0 0#64).isLt
      rw [BitVec.toNat_ofNat, hr10, ← hBd, hrem, divw_rem x.a (d := x.B) hja,
        Nat.mul_comm 18446744073709551616, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hBpos) hBlt)
    case mem =>
      have hdig : BitVec.ofNat 64 ((18446744073709551616 * s.regs.rdx.toBitVec.toNat +
              (x.a.getD (s.regs.rcx.toBitVec - 1#64).toNat 0#64).toNat) / s.regs.r10.toBitVec.toNat) =
          BitVec.ofNat 64 ((natOfWords (x.a.drop ((s.regs.rcx.toBitVec - 1#64).toNat + 1)) % x.B * 2 ^ 64 +
              (x.a.getD (s.regs.rcx.toBitVec - 1#64).toNat 0#64).toNat) / x.B) := by
        rw [hr10, ← hBd, hrem, Nat.mul_comm 18446744073709551616,
          show (18446744073709551616 : Nat) = 2 ^ 64 from rfl]
      rw [hdig, hdi, hr8] at hm
      have hlenG : (s.regs.rcx.toBitVec - 1#64).toNat < (x.q.take (s.regs.rcx.toBitVec - 1#64).toNat ++
          wordsOf (x.a.length - (s.regs.rcx.toBitVec - 1#64).toNat)
            (natOfWords (x.a.drop (s.regs.rcx.toBitVec - 1#64).toNat) / x.B) ++ x.q.drop x.a.length).length := by
        simp only [List.length_append, wordsOf_length, List.length_take, List.length_drop]; omega
      simp only [BMem, below]
      rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rcx.toBitVec - 1#64) x.a hja,
        ConLecheX86.WordArrays.words_splitB _ (s.regs.rcx.toBitVec - 1#64) _ hlenG,
        divw_step x.a hBpos hja, List.append_assoc, List.cons_append,
        mid_take' _ _ _ hPl, mid_getD' _ _ _ hPl, mid_drop' _ _ _ hPl]
      xsep hm
  ·
    rename_i _ hz
    have hc0 : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
    rw [hc0] at hrem
    obtain ⟨w0, rt, hr⟩ : ∃ w0 rt, x.r = w0 :: rt := by
      cases h : x.r with
      | nil => rw [h] at hbr; simp at hbr
      | cons w rt => exact ⟨w, rt, rfl⟩
    rw [← hr9, hr, X86WP.Heap.pointsToWords64_cons]
    xrun hk
    rw [neg_sbb_neg]
    obtain ⟨h1, h2, h3⟩ := rem_word s.regs.rdx.toBitVec rt
    have hwl := wordsOf_length x.a.length (x.A / x.B)
    have hres : Res x x.a.length (wordsOf x.a.length (x.A / x.B) ++ x.q.drop x.a.length) (s.regs.rdx.toBitVec :: rt) := by
      refine ⟨?_, List.drop_left' hwl, by rw [hr]; rfl, by rw [hlb, hr]; rfl, Nat.le_refl _, ?_, ?_⟩
      · rw [List.length_append, List.length_drop, hwl]; omega
      · rw [List.take_left' hwl]; exact divw_end x.a hBpos
      · rw [hlb]
        show natOfWords [s.regs.rdx.toBitVec] = _
        rw [natOfWords_cons, natOfWords_nil, hrem, List.drop_zero, Nat.mul_zero, Nat.add_zero]
    xcut (.stripQ x.a.length (wordsOf x.a.length (x.A / x.B) ++ x.q.drop x.a.length) (s.regs.rdx.toBitVec :: rt))
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hr8, by rw [hlb]; exact h1, by rw [h2, hrem, List.drop_zero], h3, Nat.le_of_eq hsn, ?_⟩
      intro i hi1 hi2; rw [hsn] at hi1; omega
    case mem =>
      rw [hc0, List.take_zero, List.nil_append, Nat.sub_zero, List.drop_zero, hdi, hr8, hr9] at hm
      simp only [BMem, below, X86WP.Heap.pointsToWords64_cons]
      xsep hm
    case meas =>
      show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 62 + s.regs.rcx.toBitVec.toNat
      rw [hsn, hc0]; omega

/-! ## The digits go down -/

set_option maxHeartbeats 1000000 in
theorem r_dLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (Q W : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.dLoop Q W) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hd, hr8, hr9, hsi, hdi, hdx, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hB := strip_B_pos x hb1 hcb
  have hres := res_digits hF h2 hle hB hd
  obtain ⟨hQl, -, -⟩ := hd.done hB
  have hWl := hd.len
  have hm0 : x.mw = x.a.length - x.b.length + 1 := rfl
  have hql := qLast_length hQl hWl h2 hle haq
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hdi' : s.regs.rdi.toBitVec = s.regs.r8.toBitVec + BitVec.ofNat 64 (8 * (x.b.length - 1)) := by rw [hdi, hr8]
  have hrD : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.mw) := by
    rw [hdi']; exact X86WP.RdOK.of_wr (hwQ.sub _ _ (by omega))
  have hsn : s.regs.rsi.toBitVec.toNat = x.mw := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hi1 := inc_toNat' s.regs.r11.toBitVec (by omega)
  have hTl : (Q.take s.regs.r11.toBitVec.toNat).length = s.regs.r11.toBitVec.toNat := by rw [List.length_take]; omega
  have hv : ((qLast x Q W).drop (s.regs.r11.toBitVec.toNat + 1)).getD (x.b.length - 1 - 1) 0#64 = Q.getD s.regs.r11.toBitVec.toNat 0#64 := by
    rw [getD_dropW, show s.regs.r11.toBitVec.toNat + 1 + (x.b.length - 1 - 1) = x.b.length - 1 + s.regs.r11.toBitVec.toNat by omega, qLast,
      getD_right _ _ _ (by rw [List.length_take]; omega), strip_getD_append _ _ (by rw [List.length_take]; omega), getD_takeW _ hj]
  have hlen : s.regs.r11.toBitVec.toNat + (x.b.length - 1) < (Q.take s.regs.r11.toBitVec.toNat ++ (qLast x Q W).drop s.regs.r11.toBitVec.toNat).length := by
    rw [List.length_append, List.length_drop, hTl, hql]; omega
  have hlen' : s.regs.r11.toBitVec.toNat + (x.b.length - 1) <
      ((Q.take s.regs.r11.toBitVec.toNat ++ [Q.getD s.regs.r11.toBitVec.toNat 0#64]) ++ (qLast x Q W).drop (s.regs.r11.toBitVec.toNat + 1)).length := by
    simp only [List.length_append, List.length_drop, hTl, hql, List.length_singleton]; omega
  simp only [BMem, below]
  rw [← hr8, words_split2 _ _ s.regs.r11.toBitVec _ hdi' (by omega) hlen, Pilot.out_take _ _ hTl, Pilot.out_drop _ _ hTl, hv]
  xrun hk
  ·
    rename_i hlt
    have hlt' := ult_true hlt
    rw [hi1, hsn] at hlt'
    xcut (.dLoop Q W)
    case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, h2, hle, hd, hr8, hr9, hsi, hdi, hdx, by rw [hi1]; exact hlt'⟩
    case mem =>
      simp only [BMem, below]
      rw [hi1, ← hr8, take_succ_getD _ (by omega), words_split2 _ _ s.regs.r11.toBitVec _ hdi' (by omega) hlen', Pilot.new_take _ _ _ hTl,
        Pilot.new_getD _ _ _ hTl, Pilot.new_drop _ _ _ hTl, hv]
      xsep hm
    case meas => rw [hi1]; omega
  ·
    rename_i hge
    have hge' := ult_false hge
    rw [hi1, hsn] at hge'
    have hkm : x.mw = s.regs.r11.toBitVec.toNat + 1 := by omega
    xcut (.stripR x.mw (Q.take x.mw ++ (qLast x Q W).drop x.mw) (W ++ (rLast x).drop x.b.length))
    case pre =>
      have hdn : s.regs.rdx.toBitVec.toNat = x.b.length := by rw [hdx]; exact toNat_ofNat_lt (by omega)
      exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hsi, hr8, hr9, Nat.le_of_eq hdn, fun i hi1 hi2 => by rw [hdn] at hi1; omega⟩
    case mem =>
      simp only [BMem, below]
      rw [hkm, ← hr8, take_succ_getD _ (by omega), words_split2 _ _ s.regs.r11.toBitVec _ hdi' (by omega) hlen', Pilot.new_take _ _ _ hTl,
        Pilot.new_getD _ _ _ hTl, Pilot.new_drop _ _ _ hTl, hv]
      xsep hm
    case meas =>
      show 2 ^ 60 + s.regs.rdx.toBitVec.toNat < 2 ^ 63 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
      rw [hdx, toNat_ofNat_lt (by omega)]; omega

/-! ## The strips -/

theorem r_stripR {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (q' r' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.stripR c q' r') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hsi, hr8, hr9, hdx, hz⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrl := hres.rl
  have hcl := hres.cl
  have hsn : s.regs.rsi.toBitVec.toNat = c := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hexit : (s.regs.rdx.toBitVec.toNat = 0 ∨ r'.getD (s.regs.rdx.toBitVec.toNat - 1) 0#64 ≠ 0#64) →
      natOfWords (r'.take s.regs.rdx.toBitVec.toNat) = x.A % x.B ∧ Canonical (r'.take s.regs.rdx.toBitVec.toNat) := fun htop => by
    obtain ⟨hv, hc⟩ := strip_exit r' hdx (by omega) hz htop
    exact ⟨hv.trans hres.rv, hc⟩
  simp only [BMem, below]
  rw [← hr9]
  xrun hk
  ·
    rename_i hnz
    have hpos : 1 ≤ s.regs.rdx.toBitVec.toNat := strip_pos (by simpa using hnz)
    have hdec := strip_dec _ hpos
    rw [ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r9.toBitVec s.regs.rdx.toBitVec r' hpos (by omega)]
    xrun hk
    ·
      rename_i h0
      xcut (.stripR c q' r')
      case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hsi, hr8, hr9, by rw [hdec]; omega, by rw [hdec]; exact strip_step r' (by omega) hz h0⟩
      case mem =>
        rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r9.toBitVec s.regs.rdx.toBitVec r' hpos (by omega), hr9] at hm
        exact hm
      case meas => rw [hdec]; omega
    ·
      rename_i hne
      obtain ⟨h1, h2⟩ := hexit (Or.inr (by simpa using hne))
      xcut (.stripQ c q' r')
      case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hr8, hdx, h1, h2, Nat.le_of_eq hsn, fun i hi1 hi2 => by rw [hsn] at hi1; omega⟩
      case mem =>
        rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r9.toBitVec s.regs.rdx.toBitVec r' hpos (by omega), hr9] at hm
        exact hm
      case meas =>
        show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 60 + s.regs.rdx.toBitVec.toNat
        rw [hsn]; omega
  ·
    rename_i h0
    obtain ⟨h1, h2⟩ := hexit (Or.inl (by rw [h0]; rfl))
    xcut (.stripQ c q' r')
    case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hr8, hdx, h1, h2, Nat.le_of_eq hsn, fun i hi1 hi2 => by rw [hsn] at hi1; omega⟩
    case mem => rw [hr9] at hm; exact hm
    case meas =>
      show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 60 + s.regs.rdx.toBitVec.toNat
      rw [hsn]; omega

theorem r_stripQ {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (q' r' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.stripQ c q' r') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hr8, hdx, hRv, hRc, hax, hz⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact stk8_ret hstk
  have hql := hres.ql
  have hcl := hres.cl
  have hret : (s.regs.rax.toBitVec.toNat = 0 ∨ q'.getD (s.regs.rax.toBitVec.toNat - 1) 0#64 ≠ 0#64) →
      DivResult x s.regs.rax.toBitVec s.regs.rdx.toBitVec q' r' := fun htop => by
    obtain ⟨hv, hc⟩ := strip_exit q' hax (by omega) hz htop
    exact ⟨hql, hres.rl, Nat.le_trans hax hcl, hdx, hv.trans hres.qv, hRv, hc, hRc, hres.qd, hres.rd⟩
  simp only [BMem, below]
  rw [← hr8, ← hsp]
  xrun hk
  ·
    rename_i hnz
    have hpos : 1 ≤ s.regs.rax.toBitVec.toNat := strip_pos (by simpa using hnz)
    have hdec := strip_dec _ hpos
    rw [ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r8.toBitVec s.regs.rax.toBitVec q' hpos (by omega)]
    xrun hk
    ·
      rename_i h0
      xcut (.stripQ c q' r')
      case pre => exact ⟨⟨hsp, hsaved, hdf, hkept, hstk⟩, hF, hres, hr8, hdx, hRv, hRc, by rw [hdec]; omega, by rw [hdec]; exact strip_step q' (by omega) hz h0⟩
      case mem =>
        rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r8.toBitVec s.regs.rax.toBitVec q' hpos (by omega), hr8, hsp] at hm
        exact hm
      case meas => rw [hdec]; omega
    ·
      rename_i hne
      xend
      rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r8.toBitVec s.regs.rax.toBitVec q' hpos (by omega), hr8, hsp] at hm
      exact dw_ret q' r' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (hret (Or.inr (by simpa using hne))) hm
  ·
    rename_i h0
    xend
    rw [hr8, hsp] at hm
    exact dw_ret q' r' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (hret (Or.inl (by rw [h0]; rfl))) hm

end ConLecheX86.F2.Prove.Nat.DivWords
