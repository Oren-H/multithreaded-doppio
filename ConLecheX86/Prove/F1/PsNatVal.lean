import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.Swar

open Kraken.X64

open X86WP.Heap X86WP.Mech
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.Prove.F1.PsNat

theorem isD_ne_lf {c : BitVec 8} (h : IsD c) : c ≠ 0x0A#8 := by
  intro hc; subst hc; simp [IsD] at h

theorem isD_ne_minus {c : BitVec 8} (h : IsD c) : c ≠ 0x2D#8 := by
  intro hc; subst hc; simp [IsD] at h

theorem isDigit_of {c : BitVec 8} (h : IsD c) : ConLeche.Json.isDigit (UInt8.ofBitVec c) = true := by
  unfold ConLeche.Json.isDigit
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ofBitVec_toNat]
  simp only [IsD] at h
  exact ⟨h.1, h.2⟩

theorem not_isDigit_of {c : BitVec 8} (h : ¬ IsD c) : ConLeche.Json.isDigit (UInt8.ofBitVec c) = false := by
  unfold ConLeche.Json.isDigit
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le, ofBitVec_toNat]
  simp only [IsD] at h
  have e1 : (0x30 : UInt8).toNat = 0x30 := rfl
  have e2 : (0x39 : UInt8).toNat = 0x39 := rfl
  rw [e1, e2]; omega

theorem tw_digits {D r : List UInt8} (hD : ∀ c ∈ D, ConLeche.Json.isDigit c = true)
    (hr : ∀ c ∈ r.head?, ConLeche.Json.isDigit c = false) :
    (D ++ r).takeWhile ConLeche.Json.isDigit = D ∧ (D ++ r).dropWhile ConLeche.Json.isDigit = r := by
  induction D with
  | nil =>
    cases r with
    | nil => simp
    | cons c r => simp [hr c rfl]
  | cons a D ih =>
    have ha := hD a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun c hc => hD c (by simp [hc]))
    simp [ha, h1, h2]

theorem digits_mem {L : List (BitVec 8)} {n : Nat} (hn : n ≤ L.length)
    (hd : ∀ i (hi : i < n), IsD (L[i]'(by omega))) :
    ∀ c ∈ bytesU (L.take n), ConLeche.Json.isDigit c = true := by
  intro c hc
  simp only [bytesU, List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_take]
  simp only [List.length_take] at hi
  exact isDigit_of (hd i (by omega))

theorem nolf_take {L : List (BitVec 8)} {n : Nat} (hn : n ≤ L.length)
    (h : ∀ i (hi : i < n), L[i]'(by omega) ≠ 0x0A#8) : 0x0A#8 ∉ L.take n := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at he
  simp only [List.length_take] at hi
  exact h i (by omega) he

theorem head_nd {L : List (BitVec 8)} {n : Nat} (hn : n < L.length) (hnd : ¬ IsD L[n]) :
    ∀ c ∈ (line (L.drop n)).head?, ConLeche.Json.isDigit c = false := by
  intro c hc
  by_cases hl : L[n] = 0x0A#8
  · rw [line_of_lf hn hl] at hc; simp at hc
  · rw [line_of_ne hn hl] at hc
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc; exact not_isDigit_of hnd

/-- A digit run of length `n ≥ 1` (not `0` followed by more digits) followed by a non-digit: con-leche's number
reader reads its value. -/
theorem parse_pos {L : List (BitVec 8)} {n : Nat} (hn1 : 1 ≤ n) (hn : n < L.length)
    (hd : ∀ i (hi : i < n), IsD (L[i]'(by omega))) (hnd : ¬ IsD L[n])
    (h0 : L[0]'(by omega) ≠ 0x30#8 ∨ n = 1) :
    0x0A#8 ∉ L.take n ∧
      ConLeche.Json.parseNumber (line L) = some (((val L n : Nat) : Int), (line L).drop n) := by
  have hnl : ∀ j (hj : j < n), L[j]'(by omega) ≠ 0x0A#8 := fun j hj => isD_ne_lf (hd j hj)
  refine ⟨nolf_take (by omega) hnl, ?_⟩
  have hl := line_drop (k := n) (by omega) hnl
  have hD := digits_mem (n := n) (by omega) hd
  have hr := head_nd hn hnd
  obtain ⟨htw, hdw⟩ := tw_digits hD hr
  have hDlen : (bytesU (L.take n)).length = n := by simp [bytesU]; omega
  have hdrop : (line L).drop n = line (L.drop n) := by
    rw [hl, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp
  rw [hdrop]
  have hcons : bytesU (L.take n) = UInt8.ofBitVec (L[0]'(by omega)) :: bytesU ((L.drop 1).take (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases L with
    | nil => simp at hn
    | cons a L' => simp [bytesU, List.take_succ_cons]
  have hm : UInt8.ofBitVec (L[0]'(by omega)) ≠ 0x2D := by
    intro he; apply isD_ne_minus (hd 0 (by omega))
    have := congrArg UInt8.toBitVec he; simpa using this
  have hpi : ConLeche.Json.parseInt (line L) = some (val L n, line (L.drop n)) := by
    unfold ConLeche.Json.parseInt
    rw [hl, htw, hdw]
    dsimp only
    have hne : (bytesU (L.take n)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; intro he; rw [he] at hDlen; simp at hDlen; omega
    have hz : ((bytesU (L.take n)).head? == some 0x30 && (bytesU (L.take n)).length != 1) = false := by
      rcases h0 with h0 | h0
      · rw [hcons]
        simp only [List.head?_cons, Bool.and_eq_false_iff]
        left
        simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
        intro he; apply h0; have := congrArg UInt8.toBitVec he; simpa using this
      · rw [hDlen, h0]; simp
    rw [hne, hz]; simp [val, bytesU]
  unfold ConLeche.Json.parseNumber
  rw [hl, hcons, List.cons_append]
  split
  · rename_i _ _ he; exact absurd (List.cons.inj he).1 hm
  · rw [← List.cons_append, ← hcons, ← hl, hpi]; rfl

/-- `-0` followed by a non-digit: con-leche's number reader reads `0`. -/
theorem parse_negzero {L : List (BitVec 8)} (h3 : 2 < L.length) (hm : L[0]'(by omega) = 0x2D#8)
    (h0 : L[1]'(by omega) = 0x30#8) (hnd : ¬ IsD L[2]) :
    0x0A#8 ∉ L.take 2 ∧ ConLeche.Json.parseNumber (line L) = some (((0 : Nat) : Int), (line L).drop 2) := by
  have hnl : ∀ j (hj : j < 2), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hm]; decide
    · rw [h0]; decide
  refine ⟨nolf_take (by omega) hnl, ?_⟩
  have hl := line_drop (k := 2) (by omega) hnl
  have hr := head_nd (by omega) hnd
  have h2 : bytesU (L.take 2) = [0x2D, 0x30] := by
    match L, h3, hm, h0 with
    | a :: b :: L', _, hm, h0 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm h0
      simp [bytesU, List.take_succ_cons, hm, h0]
  have hdrop : (line L).drop 2 = line (L.drop 2) := by rw [hl, h2]; rfl
  rw [hdrop, hl, h2]
  have hd1 : ∀ c ∈ [(0x30 : UInt8)], ConLeche.Json.isDigit c = true := by decide
  obtain ⟨htw, hdw⟩ := tw_digits hd1 hr
  show ConLeche.Json.parseNumber (0x2D :: ([0x30] ++ line (L.drop 2))) = _
  unfold ConLeche.Json.parseNumber
  simp only
  unfold ConLeche.Json.parseInt
  rw [htw, hdw]
  simp [ConLeche.Json.digitsValue]

/-- A value of `n` digits is below `10 ^ n`. -/
theorem digitsValue_lt : ∀ (ds : List UInt8) (a : Nat), (∀ c ∈ ds, ConLeche.Json.isDigit c = true) →
    ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) a < (a + 1) * 10 ^ ds.length
  | [], a, _ => by simp
  | d :: ds, a, h => by
    have hd := h d (by simp)
    unfold ConLeche.Json.isDigit at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
    have ih := digitsValue_lt ds (10 * a + (d.toNat - 0x30)) (fun c hc => h c (by simp [hc]))
    simp only [List.foldl_cons, List.length_cons]
    have : (10 * a + (d.toNat - 0x30) + 1) * 10 ^ ds.length ≤ (a + 1) * 10 ^ (ds.length + 1) := by
      rw [Nat.pow_succ]
      have : 10 * a + (d.toNat - 0x30) + 1 ≤ (a + 1) * 10 := by
        have : d.toNat ≤ 0x39 := hd.2
        simp at this ⊢; omega
      calc (10 * a + (d.toNat - 0x30) + 1) * 10 ^ ds.length ≤ ((a + 1) * 10) * 10 ^ ds.length :=
            Nat.mul_le_mul_right _ this
        _ = (a + 1) * (10 ^ ds.length * 10) := by rw [Nat.mul_assoc, Nat.mul_comm 10]
    exact Nat.lt_of_lt_of_le ih this

theorem val_lt {L : List (BitVec 8)} {n : Nat} (hn : n ≤ L.length)
    (hd : ∀ i (hi : i < n), IsD (L[i]'(by omega))) : val L n < 10 ^ n := by
  have := digitsValue_lt ((L.take n).map UInt8.ofBitVec) 0 (digits_mem hn hd)
  simp only [List.length_map, List.length_take, Nat.min_eq_left hn, Nat.zero_add, Nat.one_mul] at this
  exact this

/-- One more digit: `val (n + 1) = 10 * val n + d`. -/
theorem val_succ {L : List (BitVec 8)} {n : Nat} (hn : n < L.length) :
    val L (n + 1) = 10 * val L n + ((L[n]).toNat - 0x30) := by
  simp only [val, ConLeche.Json.digitsValue, List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some,
    List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, ofBitVec_toNat]

/-- Among the first 8 bytes, not all digits: the first non-digit. -/
theorem first_nd {L : List (BitVec 8)} (h8 : 8 ≤ L.length) (h : ¬ ∀ i (hi : i < 8), IsD (L[i]'(by omega))) :
    ∃ n, ∃ hn : n < 8, (∀ i (hi : i < n), IsD (L[i]'(by omega))) ∧ ¬ IsD (L[n]'(by omega)) := by
  apply Classical.byContradiction
  intro hc
  apply h
  have : ∀ k, (hk8 : k ≤ 8) → ∀ i (hi : i < k), IsD (L[i]'(by omega)) := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_ge i k with h1 | h1
      · exact ih (by omega) i h1
      · have hik : i = k := by omega
        subst hik
        apply Classical.byContradiction
        intro hd
        exact hc ⟨i, by omega, ih (by omega), hd⟩
  exact this 8 (Nat.le_refl 8)

/-- A run of digits stops before the line's LF. -/
theorem digits_le_lf {L : List (BitVec 8)} {j e : Nat} (he : L[e]? = some 0x0A#8) (hj : j ≤ L.length)
    (hd : ∀ i (hi : i < j), IsD (L[i]'(by omega))) : j ≤ e := by
  apply Classical.byContradiction
  intro hlt
  have hel : e < L.length := by omega
  rw [List.getElem?_eq_getElem hel, Option.some.injEq] at he
  exact isD_ne_lf (hd e (by omega)) he

/-! ## The digit test of the loop (`movzbl; subl $48; cmpl $9; jbe`) -/

theorem sub48_toNat {L : List (BitVec 8)} {j : Nat} (hj : j < L.length) :
    (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop j).take 1)) - 48#32).toNat =
      (2 ^ 32 - 48 + (L[j]).toNat) % 2 ^ 32 := by
  rw [BitVec.toNat_sub, byte32_toNat hj]; rfl

theorem isD_of_ult {L : List (BitVec 8)} {j : Nat} (hj : j < L.length)
    (h : (9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop j).take 1)) - 48#32) = false) :
    IsD (L[j]) := by
  have hb := (L[j]).isLt
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, sub48_toNat hj] at h
  simp only [IsD]
  have : (9#32).toNat = 9 := rfl
  omega

theorem not_isD_of_ult {L : List (BitVec 8)} {j : Nat} (hj : j < L.length)
    (h : (9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop j).take 1)) - 48#32) = true) :
    ¬ IsD (L[j]) := by
  have hb := (L[j]).isLt
  simp only [BitVec.ult, decide_eq_true_eq, sub48_toNat hj] at h
  simp only [IsD]
  have : (9#32).toNat = 9 := rfl
  omega

/-- The digit's value as the code computes it (`rcx` after `subl $48`). -/
theorem digit_val {L : List (BitVec 8)} {j : Nat} (hj : j < L.length) (hd : IsD (L[j])) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop j).take 1)) - 48#32) =
      BitVec.ofNat 64 ((L[j]).toNat - 0x30) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, sub48_toNat hj, BitVec.toNat_ofNat]
  simp only [IsD] at hd
  omega

/-- One loop turn: `rax' = rcx + 2 * (rax + 4 * rax) = 10 * v + d` (modulo `2^64`). -/
theorem step_val (v d : Nat) :
    BitVec.ofNat 64 d + (BitVec.ofNat 64 v + BitVec.ofNat 64 v * 4#64) * 2#64 = BitVec.ofNat 64 (10 * v + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

end ConLecheX86.Prove.F1.PsNat
