import ConLecheX86.Plain.F2.Prove.F1.PsLines2Read

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- `,"fn":` -/
abbrev bFn : List (BitVec 8) := [0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8]

/-- The known bytes before a number of `n` digits. -/
def preB (n : Nat) : List (BitVec 8) := bFn.drop (n - 2)

/-- The word the loop xors with: the known bytes, then `n` times `0`. -/
def tailW (n : Nat) : BitVec 64 := wordOfBytes .W64 (preB n ++ List.replicate n 0x30#8)

theorem preB_length {n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) : (preB n).length = 8 - n := by
  rw [preB, List.length_drop, show bFn.length = 6 from rfl]; omega

/-- The digits padded with `0`. -/
def padB (n : Nat) (D : List (BitVec 8)) : List (BitVec 8) := List.replicate (8 - n) 0x30#8 ++ D.take n

theorem padB_length {n : Nat} {D : List (BitVec 8)} (h8 : n ≤ 8) (hD : n ≤ D.length) : (padB n D).length = 8 := by
  rw [padB, List.length_append, List.length_replicate, List.length_take]; omega

/-- **The window without its known bytes.** -/
theorem xor_tail {n : Nat} {D : List (BitVec 8)} (h2 : 2 ≤ n) (h8 : n ≤ 8) (hD : n ≤ D.length) :
    wordOfBytes .W64 (preB n ++ D.take n) ^^^ tailW n = xw (padB n D) := by
  have hp := preB_length h2 h8
  have l1 : (preB n ++ D.take n).length = 8 := by rw [List.length_append, hp, List.length_take]; omega
  have l2 : (preB n ++ List.replicate n 0x30#8).length = 8 := by rw [List.length_append, hp, List.length_replicate]; omega
  have l3 := padB_length (D := D) h8 hD
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, tailW, wob_toNat _ l1, wob_toNat _ l2, xw_toNat (by omega),
    hor_xor _ _ (by rw [List.length_map, List.length_map, l1, l2]) map_toNat_lt map_toNat_lt]
  congr 1
  apply List.ext_getElem
  · rw [List.length_zipWith, List.length_map, List.length_map, l1, l2, dl_length (by omega)]; rfl
  · intro i h1 h2'
    have hi : i < 8 := by rw [dl_length (by omega)] at h2'; exact h2'
    simp only [List.getElem_zipWith, List.getElem_map, dl_getElem, padB, ← BitVec.toNat_xor]
    congr 1
    by_cases hc : i < 8 - n
    · rw [List.getElem_append_left (by rw [hp]; exact hc), List.getElem_append_left (by rw [hp]; exact hc),
        List.getElem_append_left (by rw [List.length_replicate]; exact hc), List.getElem_replicate, BitVec.xor_self, BitVec.xor_self]
    · rw [List.getElem_append_right (by rw [hp]; omega), List.getElem_append_right (by rw [hp]; omega),
        List.getElem_append_right (by rw [List.length_replicate]; omega), List.getElem_replicate]
      simp only [hp, List.length_replicate]

theorem padB_get {n : Nat} {D : List (BitVec 8)} (h8 : n ≤ 8) (hD : n ≤ D.length) {i : Nat} (hi : i < 8) :
    (padB n D)[i]'(by rw [padB_length h8 hD]; exact hi) =
      if h : i < 8 - n then 0x30#8 else D[i - (8 - n)]'(by omega) := by
  unfold padB
  split
  · rename_i h
    rw [List.getElem_append_left (by rw [List.length_replicate]; exact h), List.getElem_replicate]
  · rename_i h
    rw [List.getElem_append_right (by rw [List.length_replicate]; omega), List.getElem_take]
    simp only [List.length_replicate]

/-- Digits without a leading zero are a number, whatever follows. -/
theorem NumAt.of_isD {L : List (BitVec 8)} {n : Nat} (hn1 : 1 ≤ n) (hn : n ≤ L.length)
    (hd : ∀ i (hi : i < n), IsD (L[i]'(by omega))) (h0 : L[0]'(by omega) ≠ 0x30#8 ∨ n = 1) : NumAt L n (val L n) := by
  have hl : (L.take n).length = n := by rw [List.length_take]; omega
  have ht : (L.take n ++ [0x2C#8]).take n = L.take n := List.take_left' hl
  have hg : ∀ i (hi : i < n), (L.take n ++ [0x2C#8])[i]'(by simp; omega) = L[i]'(by omega) := by
    intro i hi
    rw [List.getElem_append_left (by omega), List.getElem_take]
  have h := NumAt.of_digits (L := L.take n ++ [0x2C#8]) (n := n) hn1 (by simp; omega) (fun i hi => by rw [hg i hi]; exact hd i hi)
    (by
      have e : (L.take n ++ [0x2C#8])[n]'(by simp; omega) = 0x2C#8 := by
        rw [List.getElem_append_right (by omega)]; simp [hl]
      rw [e]; unfold IsD; decide)
    (by rw [hg 0 (by omega)]; exact h0)
  have hv : val (L.take n ++ [0x2C#8]) n = val L n := by unfold val; rw [ht]
  rw [hv] at h
  exact ⟨h.pos, by rw [← ht]; exact h.bytes, h.lt, h.lead⟩

theorem val_pad {n : Nat} {D : List (BitVec 8)} (h8 : n ≤ 8) (hD : n ≤ D.length) (hd : ∀ i (hi : i < n), IsD (D[i]'(by omega))) :
    val (padB n D) 8 = val D n := by
  have l3 := padB_length (D := D) h8 hD
  rw [val_eq_decv (Nat.le_refl 8) (fun i hi h => by
      rw [padB_get h8 hD hi]
      split
      · unfold IsD; decide
      · exact hd _ (by omega)), val_eq_decv h8 (fun i hi h => hd i hi)]
  have e : (dl (padB n D)).take 8 = List.replicate (8 - n) 0 ++ (dl D).take n := by
    have e1 : (padB n D).take 8 = padB n D := List.take_of_length_le (by omega)
    unfold dl
    rw [e1, List.take_of_length_le (by rw [List.length_map]; omega), ← List.map_take, List.take_take, Nat.min_eq_left h8, padB, List.map_append,
      List.map_replicate]
    rfl
  rw [e, decv_rep0]

/-- **The window over a list**: with the known bytes in front it is the padded digits' word. -/
theorem tail_win {L : List (BitVec 8)} {o n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) (hL : o + n ≤ L.length) (ho : 8 ≤ o + n)
    (hpre : (L.drop (o + n - 8)).take (8 - n) = preB n) : win L (o + n - 8) ^^^ tailW n = xw (padB n (L.drop o)) := by
  rw [← xor_tail h2 h8 (by rw [List.length_drop]; omega)]
  congr 1
  show wordOfBytes .W64 ((L.drop (o + n - 8)).take 8) = _
  have e : (L.drop (o + n - 8)).take 8 = (L.drop (o + n - 8)).take (8 - n) ++ ((L.drop (o + n - 8)).drop (8 - n)).take n := by
    have h := List.take_add (l := L.drop (o + n - 8)) (i := 8 - n) (j := n)
    rwa [show 8 - n + n = 8 by omega] at h
  rw [e, hpre, List.drop_drop, show o + n - 8 + (8 - n) = o by omega]

/-- All eight bytes are digits and the first of the number is no `0`: the number. -/
theorem tail_full {D : List (BitVec 8)} {n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) (hD : n ≤ D.length) (hz : mk (padB n D) = 0#64)
    (h0 : D[0]'(by omega) ≠ 0x30#8) :
    NumAt D n (val D n) ∧ fold (xw (padB n D)) = BitVec.ofNat 64 (val D n) := by
  have l3 := padB_length (D := D) h8 hD
  have hall := (mk_eq_zero_iff (by omega)).1 hz
  have hd : ∀ i (hi : i < n), IsD (D[i]'(by omega)) := by
    intro i hi
    have h := hall (8 - n + i) (by omega)
    rw [padB_get h8 hD (by omega), dif_neg (by omega)] at h
    have e : 8 - n + i - (8 - n) = i := by omega
    simpa only [e] using h
  exact ⟨NumAt.of_isD (by omega) hD hd (Or.inl h0), by rw [fold_eight (by omega) hall, val_pad h8 hD hd]⟩

/-! ## The lowest set bit by `x & -x` and `bsr` -/

theorem and_compl : ∀ (m a b : Nat), a + b + 1 = 2 ^ m → a &&& b = 0 := by
  intro m a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have hb : b = 2 ^ m - (a + 1) := by omega
  rw [Nat.testBit_and, hb, Nat.testBit_two_pow_sub_succ (by omega), Nat.zero_testBit]
  cases a.testBit i <;> simp

theorem low_bit {x : BitVec 64} {k R : Nat} (h : x.toNat = 2 ^ k * (2 * R + 1)) : (x &&& (0#64 - x)).toNat = 2 ^ k := by
  have hx := x.isLt
  have hk : k < 64 := by
    refine Nat.lt_of_not_le fun hc => ?_
    have h1 : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hc
    have h2 : 2 ^ k * 1 ≤ 2 ^ k * (2 * R + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hs : 2 ^ 64 = 2 ^ k * (2 * 2 ^ (63 - k)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hR : R + 1 ≤ 2 ^ (63 - k) := by
    have h1 : 2 ^ k * (2 * R + 1) < 2 ^ k * (2 * 2 ^ (63 - k)) := by rw [← h, ← hs]; exact hx
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hn : (0#64 - x).toNat = 2 ^ k * (2 * (2 ^ (63 - k) - (R + 1)) + 1) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.mul_pos (Nat.two_pow_pos k) (by omega))), hs, ← Nat.mul_sub]
    congr 1; omega
  rw [BitVec.toNat_and, h, hn, Nat.mul_comm (2 ^ k), Nat.mul_comm (2 ^ k), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib,
    Nat.shiftLeft_eq]
  have e : (2 * R + 1) &&& (2 * (2 ^ (63 - k) - (R + 1)) + 1) = 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have h0 := and_compl (63 - k) R (2 ^ (63 - k) - (R + 1)) (by omega)
      have h1 := congrArg (fun y => y.testBit i) h0
      simp only [Nat.testBit_and, Nat.zero_testBit] at h1
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, show (2 * R + 1) / 2 = R by omega,
        show (2 * (2 ^ (63 - k) - (R + 1)) + 1) / 2 = 2 ^ (63 - k) - (R + 1) by omega, h1, Nat.testBit_succ]
      simp
  rw [e, Nat.one_mul]

theorem bsr_pow : ∀ k : Fin 64, 63#64 - (BitVec.ofNat 64 (2 ^ k.1)).clz = BitVec.ofNat 64 k.1 := by decide

/-- **`bsr` of the lowest set bit is the number of zeros below it.** -/
theorem bsr_low {x : BitVec 64} {k R : Nat} (h : x.toNat = 2 ^ k * (2 * R + 1)) (hk : k < 64) :
    63#64 - (x &&& (0#64 - x)).clz = BitVec.ofNat 64 k := by
  have e : x &&& (0#64 - x) = BitVec.ofNat 64 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [low_bit h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]
  rw [e]; exact bsr_pow ⟨k, hk⟩

/-- The mark's lowest byte, as the code finds it. -/
theorem mk_low {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) (hnd : ¬ IsD (bs[n]'(by omega))) :
    63#64 - (mk bs &&& (0#64 - mk bs)).clz = BitVec.ofNat 64 (8 * n + 7) := by
  have hlen := dl_length h8
  have hnl : n < (dl bs).length := by omega
  have hsplit : dl bs = (dl bs).take n ++ (dl bs)[n] :: (dl bs).drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have hpre : ∀ a ∈ (dl bs).take n, a ≤ 9 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, dl_getElem, ← isD_iff]
    exact hd i (by omega)
  have hdn : 10 ≤ (dl bs)[n] := by
    rw [dl_getElem]; rw [isD_iff] at hnd; omega
  obtain ⟨R, hR⟩ := mark_first ((dl bs).take n) (dl bs)[n] ((dl bs).drop (n + 1)) hpre hdn (dl_lt _ (List.getElem_mem _))
  rw [← hsplit, List.length_take, Nat.min_eq_left (by omega)] at hR
  refine bsr_low (R := R) ?_ (by omega)
  rw [mk_toNat h8, hR, Nat.pow_add, Nat.mul_assoc]
  congr 1
  simp only [Nat.reducePow]
  omega

/-- Not all are digits: the number ends at the lowest marked byte. -/
theorem tail_short {D : List (BitVec 8)} {n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) (hD : n ≤ D.length) (hz : mk (padB n D) ≠ 0#64) :
    ∃ l, ∃ hl : l < n, (∀ i (hi : i < l), IsD (D[i]'(by omega))) ∧ ¬ IsD (D[l]'(by omega)) ∧
      63#64 - (mk (padB n D) &&& (0#64 - mk (padB n D))).clz = BitVec.ofNat 64 (8 * (8 - n + l) + 7) := by
  have l3 := padB_length (D := D) h8 hD
  have hex : ∃ i, ∃ hi : i < 8, ¬ IsD ((padB n D)[i]'(by omega)) := by
    refine Classical.byContradiction fun hc => hz ((mk_eq_zero_iff (by omega)).2 fun i hi => ?_)
    exact Classical.byContradiction fun h => hc ⟨i, hi, h⟩
  have hleast : ∀ m, m ≤ 8 → (∃ i, i < m ∧ ∃ hi : i < 8, ¬ IsD ((padB n D)[i]'(by omega))) →
      ∃ i, ∃ hi : i < 8, ¬ IsD ((padB n D)[i]'(by omega)) ∧ ∀ i' (h' : i' < i), IsD ((padB n D)[i']'(by omega)) := by
    intro m
    induction m with
    | zero => rintro - ⟨i, hi, -⟩; omega
    | succ m ih =>
      intro hm ⟨i, hi, h1, h2⟩
      by_cases hc : ∃ i, i < m ∧ ∃ hi : i < 8, ¬ IsD ((padB n D)[i]'(by omega))
      · exact ih (by omega) hc
      · refine ⟨i, h1, h2, fun i' h' => Classical.byContradiction fun hn => hc ⟨i', by omega, by omega, hn⟩⟩
  obtain ⟨i, hi, hnd, hbelow⟩ := hleast 8 (Nat.le_refl 8) (by obtain ⟨i, hi, h⟩ := hex; exact ⟨i, hi, hi, h⟩)
  have hge : 8 - n ≤ i := by
    refine Nat.le_of_not_lt fun h => hnd ?_
    rw [padB_get h8 hD hi, dif_pos h]; unfold IsD; decide
  refine ⟨i - (8 - n), by omega, ?_, ?_, ?_⟩
  · intro k hk
    have h := hbelow (8 - n + k) (by omega)
    rw [padB_get h8 hD (by omega), dif_neg (by omega)] at h
    have e : 8 - n + k - (8 - n) = k := by omega
    simpa only [e] using h
  · rw [padB_get h8 hD hi, dif_neg (by omega)] at hnd; exact hnd
  · rw [mk_low (by omega) hi hbelow hnd]; congr 2; omega

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
