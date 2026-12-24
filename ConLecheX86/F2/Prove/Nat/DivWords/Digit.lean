import ConLecheX86.F2.Prove.Nat.DivWords.Addr
import ConLecheX86.F2.Prove.Nat.DivWords.GuessTwo
import ConLecheX86.Prove.Nat.DivmodStrip

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod

/-! ## The test, in numbers -/

/-- A shifted number, cut at a word: the window and the word below it. -/
theorem shift_cut (X : Nat) {s : Nat} (hs : s < 64) : X * 2 ^ s = X / 2 ^ (64 - s) * 2 ^ 64 + X * 2 ^ s % 2 ^ 64 := by
  have hp : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; lia
  have h := Nat.div_add_mod' (X * 2 ^ s) (2 ^ 64)
  have e : X * 2 ^ s / 2 ^ 64 = X / 2 ^ (64 - s) := by rw [hp]; exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)
  rw [e] at h; exact h.symm

/-- Only the lowest word counts for the word below the window. -/
theorem shift_low (X y s : Nat) : (X * 2 ^ 64 + y) * 2 ^ s % 2 ^ 64 = y * 2 ^ s % 2 ^ 64 := by
  rw [Nat.add_mul, Nat.mul_right_comm, Nat.add_comm, Nat.add_mul_mod_self_right]

/-- The top three words of a list and the rest. -/
theorem top_three (l : List (BitVec 64)) {m : Nat} (hl : l.length = m + 3) :
    natOfWords l = (((l.getD (m + 2) 0#64).toNat * 2 ^ 64 + (l.getD (m + 1) 0#64).toNat) * 2 ^ 64 + (l.getD m 0#64).toNat) * 2 ^ (64 * m) + natOfWords (l.take m) := by
  have h1 := top_two (l := l) (m := m + 1) hl
  rw [natOfWords_take_succ l m, show 64 * (m + 1) = 64 * m + 64 by lia, Nat.pow_add] at h1
  rw [h1, three_words, Nat.add_comm]

/-- The test's compare, taken back to the unshifted words. -/
theorem less_mul {bt nt S T v v0 u u0 g h : Nat} (cb : bt * S = v * T + v0) (cr : nt * S = u * T + u0) (hsp : g * v + h = u)
    (ht : h * T + u0 < g * v0) : nt < g * bt := by
  refine Nat.lt_of_mul_lt_mul_right (a := S) ?_
  have e1 : g * bt * S = g * v * T + g * v0 := by rw [Nat.mul_assoc, cb, Nat.mul_add, Nat.mul_assoc]
  have e2 : u * T = g * v * T + h * T := by rw [← hsp, Nat.add_mul]
  lia

theorem pos_of_shift {bt S T v v0 : Nat} (cb : bt * S = v * T + v0) (hT : 0 < T) (hv : 0 < v) : 0 < bt := by
  rcases Nat.eq_zero_or_pos bt with h | h
  · have := Nat.mul_pos hv hT
    rw [h, Nat.zero_mul] at cb; lia
  · exact h

/-- **A guess that the test finds too large is above the digit.** -/
theorem less_ok {b r : List (BitVec 64)} {m s g h : Nat} (hb : b.length = m + 2) (hr : r.length = m + 3) (hs : s < 64)
    (hn : 2 ^ 63 ≤ window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat)
    (hsp : g * window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat + h = window s (r.getD (m + 2) 0#64).toNat (r.getD (m + 1) 0#64).toNat * 2 ^ 64 +
      window s (r.getD (m + 1) 0#64).toNat (r.getD m 0#64).toNat % 2 ^ 64)
    (ht : h * 2 ^ 64 + (r.getD m 0#64).toNat * 2 ^ s % 2 ^ 64 < g * ((b.getD m 0#64).toNat * 2 ^ s % 2 ^ 64)) : natOfWords r / natOfWords b < g := by
  have hN := top_three r hr
  have hB : natOfWords b = _ + natOfWords (b.take m) := (top_two b hb).trans (Nat.add_comm _ _)
  have hnl := natOfWords_take_lt r m
  have cb := shift_cut ((b.getD (m + 1) 0#64).toNat * 2 ^ 64 + (b.getD m 0#64).toNat) hs
  have cr := shift_cut (((r.getD (m + 2) 0#64).toNat * 2 ^ 64 + (r.getD (m + 1) 0#64).toNat) * 2 ^ 64 + (r.getD m 0#64).toNat) hs
  rw [shift_low] at cb cr
  rw [window_split _ _ _ hs (r.getD m 0#64).isLt] at cr
  have hbt := pos_of_shift cb (by decide) (show 0 < window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat from Nat.lt_of_lt_of_le (by decide) hn)
  exact Nat.lt_of_le_of_lt (top_ge hN hB hnl hbt) ((Nat.div_lt_iff_lt_mul hbt).mpr (less_mul cb cr hsp ht))

/-! ## The two top cells of a list -/

theorem words_top2 (e p : BitVec 64) (l : List (BitVec 64)) {m : Nat} (hl : l.length = m + 2) (he : e = p + BitVec.ofNat 64 (8 * (m + 2))) :
    (p ↦₆₄* l) = (p ↦₆₄* l.take m) ∗ ((e - 16#64) ↦₆₄ l.getD m 0#64) ∗ ((e - 8#64) ↦₆₄ l.getD (m + 1) 0#64) := by
  have e1 : p + BitVec.ofNat 64 m * 8#64 = e - 16#64 := by
    rw [he, ← ConLecheX86.WordArrays.ofNat_mul8, BitVec.ofNat_add]; generalize BitVec.ofNat 64 m = M; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : e - 16#64 + 8#64 = e - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h2 : l.drop (m + 1) = [l.getD (m + 1) 0#64] := by
    rw [List.drop_eq_getElem_cons (by lia), List.drop_of_length_le (by lia), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  rw [ConLecheX86.WordArrays.words_split p l m (by lia), h2, e1, e2]
  simp only [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, SepProp.sepConj_emp]

theorem wordsRO_top2 (e p : BitVec 64) (l : List (BitVec 64)) {m : Nat} (hl : l.length = m + 2) (he : e = p + BitVec.ofNat 64 (8 * (m + 2))) :
    (p ↦₆₄ᵣ* l) = (p ↦₆₄ᵣ* l.take m) ∗ ((e - 16#64) ↦₆₄ᵣ l.getD m 0#64) ∗ ((e - 8#64) ↦₆₄ᵣ l.getD (m + 1) 0#64) := by
  have e1 : p + BitVec.ofNat 64 m * 8#64 = e - 16#64 := by
    rw [he, ← ConLecheX86.WordArrays.ofNat_mul8, BitVec.ofNat_add]; generalize BitVec.ofNat 64 m = M; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : e - 16#64 + 8#64 = e - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h2 : l.drop (m + 1) = [l.getD (m + 1) 0#64] := by
    rw [List.drop_eq_getElem_cons (by lia), List.drop_of_length_le (by lia), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  rw [ConLecheX86.WordArrays.wordsRO_split p l m (by lia), h2, e1, e2]
  simp only [X86WP.Heap.pointsToWords64RO_cons, X86WP.Heap.pointsToWords64RO_nil, SepProp.sepConj_emp]

/-- The top word of a canonical number of two words and more is not 0. -/
theorem top_ne {l : List (BitVec 64)} {m : Nat} (hc : Canonical l) (hl : l.length = m + 2) : l.getD (m + 1) 0#64 ≠ 0#64 := by
  rcases hc with h | h
  · rw [h] at hl; simp at hl
  · intro h0
    apply h
    rw [List.getLast?_eq_getElem?, show l.length - 1 = m + 1 by lia, List.getElem?_eq_getElem (by lia)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some] at h0
    rw [h0]

/-- `bsrq` of a word that is not 0: the place `k` of its first 1; shifted by `63 - k` it has its top bit set and is a word still. -/
theorem first_one {w : BitVec 64} (h : w ≠ 0#64) :
    ∃ k, k ≤ 63 ∧ BitVec.ofNat 64 63 - w.clz = BitVec.ofNat 64 k ∧ 2 ^ 63 ≤ w.toNat * 2 ^ (63 - k) ∧ w.toNat * 2 ^ (63 - k) < 2 ^ 64 := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64) h
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := w)
  have hc : (BitVec.clz w).toNat < 64 := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [show 64 - (BitVec.clz w).toNat = 0 by lia] at h2
    exact h (BitVec.eq_of_toNat_eq (by simpa using h2))
  generalize hz : (BitVec.clz w).toNat = z at h1 h2 hc
  refine ⟨63 - z, by lia, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hz]
    simp only [BitVec.toNat_ofNat]; lia
  · have := Nat.mul_le_mul_right (2 ^ (63 - (63 - z))) h1
    rwa [← Nat.pow_add, show 64 - 1 - z + (63 - (63 - z)) = 63 by lia] at this
  · have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (63 - (63 - z)))
    rwa [← Nat.pow_add, show 64 - z + (63 - (63 - z)) = 64 by lia] at this

/-- A window's word as the text makes it. -/
theorem win_word (x y : BitVec 64) {k : Nat} (h : k ≤ 63) : (x <<< (63 - k) ||| y >>> 1 >>> k).toNat = window (63 - k) x.toNat y.toNat % 2 ^ 64 := by
  have := window_word x y (s := 63 - k) (by lia)
  rwa [show 63 - (63 - k) = k by lia] at this

theorem low_word (y : BitVec 64) (s : Nat) : (y <<< s).toNat = y.toNat * 2 ^ s % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- The three compares of the test, together: `g * V'` is above `h * 2^64 + U0`. -/
theorem test_gt {g v h r : BitVec 64} (h1 : (BitVec.ofInt 64 ((g.unsigned * v.unsigned) >>> 64)).ult h = false)
    (h2 : BitVec.ofInt 64 ((g.unsigned * v.unsigned) >>> 64) ≠ h ∨ r.ult (g * v) = true) : h.toNat * 2 ^ 64 + r.toNat < g.toNat * v.toNat := by
  rw [X86WP.mul_hi_eq] at h1 h2
  have hg := g.isLt; have hv := v.isLt; have hr := r.isLt
  have hP : g.toNat * v.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hg hv
  have hm : (g * v).toNat = g.toNat * v.toNat % 2 ^ 64 := BitVec.toNat_mul g v
  have hd := Nat.div_add_mod (g.toNat * v.toNat) (2 ^ 64)
  generalize g.toNat * v.toNat = P at *
  have hq : (BitVec.ofNat 64 (P / 2 ^ 64)).toNat = P / 2 ^ 64 := by rw [BitVec.toNat_ofNat]; lia
  rw [BitVec.ult_eq_decide, hq, decide_eq_false_iff_not] at h1
  rcases h2 with h2 | h2
  · have h3 : P / 2 ^ 64 ≠ h.toNat := fun e => h2 (BitVec.eq_of_toNat_eq (hq.trans e))
    lia
  · rw [BitVec.ult_eq_decide, hm, decide_eq_true_eq] at h2
    lia

/-- The shift count in `%cl`: `k`. -/
theorem cnt_low {k : Nat} (h : k ≤ 63) : (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 k)).toNat &&& 63 = k := by
  rw [sub_cnt, BitVec.toNat_ofNat]; lia

/-- Behind `xorl $63, %ecx`: `63 - k`. -/
theorem cnt_high {k : Nat} (h : k ≤ 63) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k) ^^^ 63#32))).toNat &&& 63 = 63 - k := by
  have : ∀ i : Fin 64, (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i.val) ^^^ 63#32))).toNat &&& 63 = 63 - i.val := by decide
  exact this ⟨k, by lia⟩

variable [XHost]

/-! ## The region -/

theorem r_digit {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.digit j Q Rl) := by
  xenter hk
  obtain ⟨hA, hsp, hr10⟩ := hpre
  have hF := hA.facts
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hRl := hA.dig.len
  obtain ⟨m', hm'⟩ : ∃ m', x.b.length = m' + 2 := ⟨x.b.length - 2, by have := hA.two; lia⟩
  have hLl := low_length x j hRl
  have eb : s.regs.rdi.toBitVec = x.pb + BitVec.ofNat 64 (8 * (m' + 2)) := by rw [hA.rdi, ← hm']
  have ew : s.regs.r8.toBitVec = winA x j + BitVec.ofNat 64 (8 * (m' + 2)) := by rw [hA.r8, ← hm']
  have rb1 := b_cell hF (k := m' + 1) (by lia)
  have rb0 := b_cell hF (k := m') (by lia)
  have w1 := w_cell hF hA.lt hA.le (k := m' + 1) (by lia)
  have w0 := w_cell hF hA.lt hA.le (k := m') (by lia)
  have a1 : ∀ p : BitVec 64, p + BitVec.ofNat 64 (m' + 1) * 8#64 = p + BitVec.ofNat 64 (8 * (m' + 2)) - 8#64 := fun p => by
    rw [← ConLecheX86.WordArrays.ofNat_mul8, BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 m' = M; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a0 : ∀ p : BitVec 64, p + BitVec.ofNat 64 m' * 8#64 = p + BitVec.ofNat 64 (8 * (m' + 2)) - 16#64 := fun p => by
    rw [← ConLecheX86.WordArrays.ofNat_mul8, BitVec.ofNat_add]; generalize BitVec.ofNat 64 m' = M; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1, ← eb] at rb1
  rw [a0, ← eb] at rb0
  rw [a1, ← ew] at w1
  rw [a0, ← ew] at w0
  replace w1 := X86WP.RdOK.of_wr w1
  replace w0 := X86WP.RdOK.of_wr w0
  have hs8 := StackOK.wr (t := t) hA.stk (by decide) (j := 8) (n := 8) (by lia) (by lia)
  simp only [DMem, Win, below]
  rw [← hsp] at hs8 ⊢
  rw [wordsRO_top2 _ x.pb x.b hm' eb, words_top2 _ (winA x j) (low x j Rl) (by lia) ew]
  have hb1nz : x.b.getD (m' + 1) 0#64 ≠ 0#64 := top_ne hcb hm'
  obtain ⟨k, hk63, hk1, hk2, hk3⟩ := first_one hb1nz
  xstep 2
  refine X86WP.wpS_bsr_nz X86WP.RdM.reg64 ?_ X86WP.WrM.reg64 fun st0 => ?_
  · exact hb1nz
  have hrun : ∀ v : BitVec 64, BitVec.ofNat Width.W64.bits (Width.W64.bits - 1) - BitVec.clz v = BitVec.ofNat 64 63 - v.clz := fun _ => rfl
  simp only [hrun, Reg64s.get64, Reg64s.set64]
  rw [hk1]
  xstep 24
  simp only [cnt_low hk63, cnt_high hk63]
  rw [BitVec.or_comm (x.b.getD m' 0#64 >>> 1 >>> k)]
  have hV := win_word (x.b.getD (m' + 1) 0#64) (x.b.getD m' 0#64) hk63
  have hU1 := win_word s.regs.r10.toBitVec ((low x j Rl).getD (m' + 1) 0#64) hk63
  have hU0 := win_word ((low x j Rl).getD (m' + 1) 0#64) ((low x j Rl).getD m' 0#64) hk63
  have hV2 := low_word (x.b.getD m' 0#64) (63 - k)
  have hR2 := low_word ((low x j Rl).getD m' 0#64) (63 - k)
  rw [hr10] at hU1 ⊢
  rw [low_getD x j Rl (by lia : m' + 1 < x.b.length)] at hU1 hU0 ⊢
  generalize x.b.getD (m' + 1) 0#64 <<< (63 - k) ||| x.b.getD m' 0#64 >>> 1 >>> k = V at hV ⊢
  generalize topW x j Rl <<< (63 - k) ||| (dvd x j Rl).getD (m' + 1) 0#64 >>> 1 >>> k = U1 at hU1 ⊢
  rw [low_getD x j Rl (by lia : m' < x.b.length)] at hU0 hR2 ⊢
  generalize (dvd x j Rl).getD (m' + 1) 0#64 <<< (63 - k) ||| (dvd x j Rl).getD m' 0#64 >>> 1 >>> k = U0 at hU0 ⊢
  generalize x.b.getD m' 0#64 <<< (63 - k) = V2 at hV2 ⊢
  generalize (dvd x j Rl).getD m' 0#64 <<< (63 - k) = R2 at hR2 ⊢
  have hrl : (dvd x j Rl).length = m' + 3 := by simp only [dvd, List.length_cons, hRl, hm']
  have hs63 : 63 - k < 64 := by lia
  obtain ⟨hn, hV64⟩ := shift_ok (x.b.getD m' 0#64) hs63 hk2 hk3
  rw [Nat.mod_eq_of_lt hV64] at hV
  have hBpos : 0 < x.B := strip_B_pos x hb1 hcb
  have hlt : natOfWords (dvd x j Rl) < natOfWords x.b * 2 ^ 64 := by
    show natOfWords (x.a.getD j 0#64 :: Rl) < _
    rw [natOfWords_cons]
    exact next_lt _ (by rw [hA.dig.r]; exact Nat.mod_lt _ hBpos)
  have hle := window_le hm' hrl hs63 hlt
  have htop : topW x j Rl = (dvd x j Rl).getD (m' + 2) 0#64 := by show (dvd x j Rl).getD x.b.length 0#64 = _; rw [hm']
  rw [htop, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hV64)] at hU1
  have hG := guess_words hm' hrl hs63 hn hlt
  rw [← hV, ← hU1, ← hU0] at hG
  rw [← hV] at hn
  have hVpos : 0 < V.toNat := Nat.lt_of_lt_of_le (by decide) hn
  simp only [guessW] at hG
  have hNear : ∀ g : BitVec 64, natOfWords (dvd x j Rl) / natOfWords x.b ≤ g.toNat → g.toNat ≤ natOfWords (dvd x j Rl) / natOfWords x.b + 2 → Near x j Rl g :=
    fun g h1 h2 => ⟨h1, h2⟩
  have hmemG : DMem x R ra t j Q (low x j Rl) ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ topW x j Rl) =
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ topW x j Rl) ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.pa ↦₆₄ᵣ* x.a) ∗
        (((x.pb ↦₆₄ᵣ* x.b.take m') ∗ (((s.regs.rdi.toBitVec - 16#64) ↦₆₄ᵣ x.b.getD m' 0#64) ∗ ((s.regs.rdi.toBitVec - 8#64) ↦₆₄ᵣ x.b.getD (m' + 1) 0#64))) ∗
        (((x.pq ↦₆₄* x.a.take j) ∗ (((winA x j ↦₆₄* (low x j Rl).take m') ∗ (((s.regs.r8.toBitVec - 16#64) ↦₆₄ (dvd x j Rl).getD m' 0#64) ∗
          ((s.regs.r8.toBitVec - 8#64) ↦₆₄ (dvd x j Rl).getD (m' + 1) 0#64))) ∗ (endA x (winA x j) ↦₆₄* above x j Q))) ∗ Cells x (j + 1)))) ∗ R)) := by
    simp only [DMem, Win]
    rw [wordsRO_top2 _ x.pb x.b hm' eb, words_top2 _ (winA x j) (low x j Rl) (by lia) ew, ← hsp, low_getD x j Rl (by lia : m' < x.b.length),
      low_getD x j Rl (by lia : m' + 1 < x.b.length), SepProp.sepConj_left_comm]
  xstep 2
  ·
    rename_i hge
    have hge' : V.toNat ≤ U1.toNat := by simpa [BitVec.ult] using hge
    rw [ite_eq_left hge'] at hG
    xcut (.guess j Q Rl)
    · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp],
        hNear _ hG.1 hG.2⟩
    · rw [hmemG]; exact hm
    · lia
  ·
    rename_i hlt1
    have hlt2 : U1.toNat < V.toNat := by simpa [BitVec.ult] using hlt1
    rw [ite_eq_right (Nat.not_le.mpr hlt2)] at hG
    have hfit := guessW_fits hlt2 U0.isLt
    rw [Nat.mul_comm U1.toNat] at hfit hG
    have hdm := Nat.div_add_mod' (2 ^ 64 * U1.toNat + U0.toNat) V.toNat
    have hm64 : (2 ^ 64 * U1.toNat + U0.toNat) % V.toNat < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ hVpos) V.isLt
    refine X86WP.wpS_divq (hi := U1) (lo := U0) (d := V) (n := 2 ^ 64 * U1.toNat + U0.toNat) (by simp only [X86WP.get_low64, X86WP.get64_rdx])
      (by simp only [X86WP.get_low64, X86WP.get64_rax]) rfl X86WP.RdM.reg64 ?_ hfit X86WP.WrM.reg64 X86WP.WrM.reg64 ?_
    · intro h0; have : V = 0#64 := h0; rw [this] at hVpos; exact absurd hVpos (by decide)
    intro st1
    generalize hq : (2 ^ 64 * U1.toNat + U0.toNat) / V.toNat = q at hfit hG hdm ⊢
    generalize hrr : (2 ^ 64 * U1.toNat + U0.toNat) % V.toNat = r at hm64 hdm ⊢
    obtain ⟨g, rfl⟩ : ∃ g : BitVec 64, q = g.toNat := ⟨BitVec.ofNat 64 q, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]⟩
    obtain ⟨h, rfl⟩ : ∃ h : BitVec 64, r = h.toNat := ⟨BitVec.ofNat 64 r, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64]⟩
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
    have hin := hNear g hG.1 hG.2
    have hless : (BitVec.ofInt 64 ((g.unsigned * V2.unsigned) >>> 64)).ult h = false →
        (BitVec.ofInt 64 ((g.unsigned * V2.unsigned) >>> 64) ≠ h ∨ R2.ult (g * V2) = true) → Near x j Rl (g - 1#64) := fun h1 h2 => by
      have h3 := less_ok hm' hrl hs63 (by rw [← hV]; exact hn) (g := g.toNat) (h := h.toNat) (by rw [← hV, ← hU1, ← hU0, hdm, Nat.mul_comm])
        (by rw [← hV2, ← hR2]; exact test_gt h1 h2)
      have hg1 : (g - 1#64).toNat = g.toNat - 1 := by
        have := g.isLt
        have : 0 < g.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) h3
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      exact hNear _ (by rw [hg1]; exact Nat.le_sub_one_of_lt h3) (by rw [hg1]; exact Nat.le_trans (Nat.sub_le _ _) hG.2)
    xrun hk
    · xcut (.guess j Q Rl)
      · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hin⟩
      · rw [hmemG]; exact hm
      · lia
    · xcut (.guess j Q Rl)
      · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hin⟩
      · rw [hmemG]; exact hm
      · lia
    · rename_i h1 h2
      xcut (.guess j Q Rl)
      · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp],
          hless h1 (Or.inl (by simpa using h2))⟩
      · rw [hmemG]; exact hm
      · lia
    · rename_i h1 _ h2
      xcut (.guess j Q Rl)
      · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp],
          hless h1 (Or.inr h2)⟩
      · rw [hmemG]; exact hm
      · lia

/-- **`t` comes back from the stack, the index and the carry word are made**: on to four columns or one. -/
theorem r_guess {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.guess j Q Rl) := by
  xenter hk
  obtain ⟨hA, hsp, hN⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hA.facts
  have hRl := hA.dig.len
  have h2 := hA.two
  have rn : X86WP.RdOK s.regs.rsi.toBitVec 8 := by
    rw [hA.rsi]; have := (X86WP.RdOK.of_wr hwr).sub 0 8 (by lia); simpa using this
  have rs := StackOK.rd (t := t) hA.stk (by decide) (j := 8) (n := 8) (by lia) (by lia)
  have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec := by rw [hsp]; exact BitVec.sub_add_cancel _ _
  simp only [DMem, Cells]
  have hs' : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  rw [hs', ← hA.rsi]
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from hs'] at rs
  have hp0 : ∀ g : BitVec 64, passW x j Rl g 0 = low x j Rl := fun g => by simp only [passW, passLoop, List.nil_append, List.drop_zero]
  have hnn : (0#64 - BitVec.ofNat 64 x.b.length).toNat = 2 ^ 64 - x.b.length := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hgive : ∀ m', m' ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ topW x j Rl) ∗ (((x.pa ↦₆₄ᵣ* x.a) ∗ ((x.pb ↦₆₄ᵣ* x.b) ∗ (Win x j Q (low x j Rl) ∗
      ((s.regs.rsi.toBitVec ↦₆₄ BitVec.ofNat 64 x.b.length) ∗ (((s.regs.rsi.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (j + 1)) ∗ (((s.regs.rsi.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.mw) ∗
        ((s.regs.rsi.toBitVec + 24#64) ↦₆₄* x.r.drop 3))))))) ∗ R)) → m' ⊨ DMem x R ra t j Q (passW x j Rl s.regs.rcx.toBitVec 0) (below t) := fun m' hm' => by
    rw [hp0]
    simp only [DMem, Cells, below]
    rw [hs', ← hA.rsi]
    exact SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))) hm'
  xrun hk
  ·
    xcut (.sub j Q Rl 0)
    · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, UInt64.toBitVec_inj.mp e8, rfl, hN, by lia, rfl, rfl⟩
    · exact hgive _ hm
    · lia
  ·
    rename_i h4
    rw [BitVec.ult_eq_decide, hnn, decide_eq_false_iff_not] at h4
    xcut (.sub4 j Q Rl 0)
    · refine ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, UInt64.toBitVec_inj.mp e8, rfl, hN, ?_, rfl, rfl⟩
      simp only [BitVec.toNat_ofNat] at h4; lia
    · exact hgive _ hm
    · lia

end ConLecheX86.F2.Prove.Nat.DivWords
