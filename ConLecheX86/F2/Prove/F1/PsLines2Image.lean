import ConLecheX86.Hand.Prove.F1.PsLinesPred2

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.F2.Prove.F1.PsLines2

open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_snoc digitsN_length)
open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (win8 win8_length)
open ConLecheX86.Prove.F1.Swar (hor hor_append hor_lt wob_toNat map_toNat_lt)

/-- The eight bytes that end at the last digit of `v` (`n` digits, `pre` before them), as the 64-bit load gives them. -/
def imgW (pre : List UInt8) (n v : Nat) : BitVec 64 := wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec)

/-- Byte `k` of a word. -/
def byteAt (r : BitVec 64) (k : Nat) : Nat := r.toNat / 2 ^ (8 * k) % 256

/-- One in the top byte. -/
abbrev cOne : BitVec 64 := 72057594037927936#64
/-- The digit `9` in the top byte. -/
abbrev cNine : BitVec 64 := 4107282860161892352#64
/-- The sums behind one, two and three nines. -/
abbrev cSum1 : BitVec 64 := BitVec.ofInt 64 (-648236871364640768)
abbrev cSum2 : BitVec 64 := BitVec.ofInt 64 (-651050521620119552)
abbrev cSum3 : BitVec 64 := BitVec.ofInt 64 (-651061512441430016)

/-- What `ps_lines__step` and `ps_lines__carry` make of the image; `none`: the prediction starts anew. -/
def nextImg (r : BitVec 64) : Option (BitVec 64) :=
  if r.toNat < cNine.toNat then some (r + cOne)
  else if byteAt r 6 ≠ 57 then some (r + cSum1)
  else if byteAt r 5 ≠ 57 then some (r + cSum2)
  else if byteAt r 4 ≠ 57 then some (r + cSum3)
  else none

/-- `r` is the image of the id `N` of `n` digits, or (behind 999) a word that no file can meet beside a `:`. -/
inductive Due (n N : Nat) (r : BitVec 64) : Prop
  | img (pre : List UInt8) (hpre : pre.length = 8 - n) (h1 : 10 ^ (n - 1) ≤ N) (h2 : N < 10 ^ n)
      (h : r = imgW pre n N)
  | dead (h3 : n = 3) (h4 : byteAt r 4 ≠ 58)
      (h5 : 48 ≤ byteAt r 5 ∧ byteAt r 5 ≤ 57) (h6 : 48 ≤ byteAt r 6 ∧ byteAt r 6 ≤ 57)
      (h7 : 48 ≤ byteAt r 7 ∧ byteAt r 7 ≤ 57)

/-! ## Words as numbers -/

theorem imgW_toNat {pre : List UInt8} {n v : Nat} (hpre : pre.length = 8 - n) :
    (imgW pre n v).toNat = hor ((win8 pre n v).map UInt8.toNat) := by
  rw [imgW, wob_toNat _ (by rw [List.length_map, win8_length hpre]), List.map_map]
  rfl

private theorem ofNat_digit (v : Nat) : (UInt8.ofNat (0x30 + v % 10)).toNat = 48 + v % 10 := by
  have : v % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem u8_lt {l : List UInt8} : ∀ a ∈ l.map UInt8.toNat, a < 256 := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact b.toNat_lt

/-- The bytes before the last three digits. -/
def head3 (pre : List UInt8) (m v : Nat) : List UInt8 := (pre ++ digitsN m (v / 1000)).drop (pre.length + m - 5)

theorem win8_three {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 3)) :
    win8 pre (m + 3) v = head3 pre m v ++ [UInt8.ofNat (0x30 + v / 100 % 10), UInt8.ofNat (0x30 + v / 10 % 10),
      UInt8.ofNat (0x30 + v % 10)] := by
  unfold win8 head3
  have e : digitsN (m + 3) v = digitsN m (v / 1000) ++ [UInt8.ofNat (0x30 + v / 100 % 10),
      UInt8.ofNat (0x30 + v / 10 % 10), UInt8.ofNat (0x30 + v % 10)] := by
    rw [digitsN_snoc (m + 2) v, digitsN_snoc (m + 1) (v / 10), digitsN_snoc m (v / 10 / 10)]
    simp only [Nat.div_div_eq_div_mul, List.append_assoc, List.cons_append, List.nil_append]
  rw [e, ← List.append_assoc, List.drop_append_of_le_length (by simp [digitsN_length]; omega),
    show pre.length + (m + 3) - 8 = pre.length + m - 5 by omega]

theorem head3_length {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 3)) :
    (head3 pre m v).length = 5 := by
  simp only [head3, List.length_drop, List.length_append, digitsN_length]; omega

/-- The image as a number: the five bytes before the last three digits, then the three. -/
theorem imgW_three {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 3)) :
    (imgW pre (m + 3) v).toNat = hor ((head3 pre m v).map UInt8.toNat) +
      2 ^ 40 * ((48 + v / 100 % 10) + 256 * ((48 + v / 10 % 10) + 256 * (48 + v % 10))) := by
  rw [imgW_toNat hpre, win8_three hpre, List.map_append, hor_append, List.length_map, head3_length hpre]
  simp only [List.map_cons, List.map_nil, hor, ofNat_digit]
  omega

/-- With four digits and more the byte before the last three is a digit too. -/
def head4 (pre : List UInt8) (m v : Nat) : List UInt8 := (pre ++ digitsN m (v / 10000)).drop (pre.length + m - 4)

theorem head3_four {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 4)) :
    head3 pre (m + 1) v = head4 pre m v ++ [UInt8.ofNat (0x30 + v / 1000 % 10)] := by
  unfold head3 head4
  rw [digitsN_snoc m (v / 1000), ← List.append_assoc,
    List.drop_append_of_le_length (by simp [digitsN_length]; omega), Nat.div_div_eq_div_mul,
    show pre.length + (m + 1) - 5 = pre.length + m - 4 by omega]

theorem head4_length {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 4)) :
    (head4 pre m v).length = 4 := by
  simp only [head4, List.length_drop, List.length_append, digitsN_length]; omega

theorem hor_head4_lt {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 4)) :
    hor ((head4 pre m v).map UInt8.toNat) < 2 ^ 32 := by
  have := hor_lt _ (u8_lt (l := head4 pre m v))
  rwa [List.length_map, head4_length hpre] at this

theorem hor_head3_lt {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 3)) :
    hor ((head3 pre m v).map UInt8.toNat) < 2 ^ 40 := by
  have := hor_lt _ (u8_lt (l := head3 pre m v))
  rwa [List.length_map, head3_length hpre] at this

theorem imgW_four {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 4)) :
    (imgW pre (m + 4) v).toNat = hor ((head4 pre m v).map UInt8.toNat) +
      2 ^ 32 * ((48 + v / 1000 % 10) + 256 * ((48 + v / 100 % 10) + 256 * ((48 + v / 10 % 10) + 256 * (48 + v % 10)))) := by
  have h := imgW_three (pre := pre) (m := m + 1) (v := v) hpre
  rw [head3_four hpre, List.map_append, hor_append, List.length_map, head4_length hpre] at h
  simp only [List.map_cons, List.map_nil, hor, ofNat_digit] at h
  rw [show m + 4 = m + 1 + 3 from rfl, h]
  omega

/-! ## The step in numbers -/

/-- A word from its low half and its four upper bytes. -/
theorem split_word (r : BitVec 64) : r.toNat = r.toNat % 2 ^ 32 +
    2 ^ 32 * (byteAt r 4 + 256 * (byteAt r 5 + 256 * (byteAt r 6 + 256 * byteAt r 7))) := by
  have := r.isLt
  unfold byteAt
  omega

theorem byteAt_lt (r : BitVec 64) (k : Nat) : byteAt r k < 256 := Nat.mod_lt _ (by decide)

/-- The bytes of a word that is given by its low half and its four upper bytes. -/
theorem bytes_of {r : BitVec 64} {lo a b c d : Nat} (h : r.toNat = lo + 2 ^ 32 * (a + 256 * (b + 256 * (c + 256 * d))))
    (hlo : lo < 2 ^ 32) (ha : a < 256) (hb : b < 256) (hc : c < 256) (_hd : d < 256) :
    byteAt r 4 = a ∧ byteAt r 5 = b ∧ byteAt r 6 = c ∧ byteAt r 7 = d ∧ r.toNat % 2 ^ 32 = lo := by
  unfold byteAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The step on a word whose three upper bytes are digits: the new word by its bytes. -/
theorem nextImg_num {r r' : BitVec 64} (h5 : 48 ≤ byteAt r 5 ∧ byteAt r 5 ≤ 57) (h6 : 48 ≤ byteAt r 6 ∧ byteAt r 6 ≤ 57)
    (h7 : 48 ≤ byteAt r 7 ∧ byteAt r 7 ≤ 57) (h : nextImg r = some r') :
    (byteAt r 7 < 57 ∧ r'.toNat = r.toNat % 2 ^ 32 +
        2 ^ 32 * (byteAt r 4 + 256 * (byteAt r 5 + 256 * (byteAt r 6 + 256 * (byteAt r 7 + 1))))) ∨
    (byteAt r 7 = 57 ∧ byteAt r 6 < 57 ∧ r'.toNat = r.toNat % 2 ^ 32 +
        2 ^ 32 * (byteAt r 4 + 256 * (byteAt r 5 + 256 * (byteAt r 6 + 1 + 256 * 48)))) ∨
    (byteAt r 7 = 57 ∧ byteAt r 6 = 57 ∧ byteAt r 5 < 57 ∧ r'.toNat = r.toNat % 2 ^ 32 +
        2 ^ 32 * (byteAt r 4 + 256 * (byteAt r 5 + 1 + 256 * (48 + 256 * 48)))) ∨
    (byteAt r 7 = 57 ∧ byteAt r 6 = 57 ∧ byteAt r 5 = 57 ∧ byteAt r 4 ≠ 57 ∧ r'.toNat = r.toNat % 2 ^ 32 +
        2 ^ 32 * (byteAt r 4 + 1 + 256 * (48 + 256 * (48 + 256 * 48)))) := by
  unfold nextImg at h
  have hs := split_word r
  have h4 := byteAt_lt r 4
  have hlo : r.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have c0 : cOne.toNat = 2 ^ 56 := by decide
  have c9 : cNine.toNat = 57 * 2 ^ 56 := by decide
  have c1 : cSum1.toNat = 2 ^ 64 + 2 ^ 48 - 9 * 2 ^ 56 := by decide
  have c2 : cSum2.toNat = 2 ^ 64 + 2 ^ 40 - 9 * 2 ^ 48 - 9 * 2 ^ 56 := by decide
  have c3 : cSum3.toNat = 2 ^ 64 + 2 ^ 32 - 9 * 2 ^ 40 - 9 * 2 ^ 48 - 9 * 2 ^ 56 := by decide
  generalize r.toNat % 2 ^ 32 = lo at *
  generalize byteAt r 4 = b4 at *
  generalize byteAt r 5 = b5 at *
  generalize byteAt r 6 = b6 at *
  generalize byteAt r 7 = b7 at *
  split at h
  · rename_i hlt
    replace h := Option.some.inj h; subst h
    left
    rw [c9] at hlt
    refine ⟨by omega, ?_⟩
    rw [BitVec.toNat_add, c0]
    omega
  · rename_i hge
    rw [c9] at hge
    have h7' : b7 = 57 := by omega
    split at h
    · rename_i h6'
      replace h := Option.some.inj h; subst h
      right; left
      refine ⟨h7', by omega, ?_⟩
      rw [BitVec.toNat_add, c1]
      omega
    · rename_i h6'
      have h6' : b6 = 57 := by omega
      split at h
      · rename_i h5'
        replace h := Option.some.inj h; subst h
        right; right; left
        refine ⟨h7', h6', by omega, ?_⟩
        rw [BitVec.toNat_add, c2]
        omega
      · rename_i h5'
        have h5' : b5 = 57 := by omega
        split at h
        · rename_i h4'
          replace h := Option.some.inj h; subst h
          right; right; right
          refine ⟨h7', h6', h5', h4', ?_⟩
          rw [BitVec.toNat_add, c3]
          omega
        · cases h

/-! ## The step keeps the image -/

/-- The last three digits of a number by name. -/
theorem dig3 {N q a b c : Nat} (h : N = 1000 * q + 100 * a + 10 * b + c) (ha : a < 10) (hb : b < 10) (hc : c < 10) :
    N / 1000 = q ∧ N / 100 % 10 = a ∧ N / 10 % 10 = b ∧ N % 10 = c := by omega

theorem dig3_ex (N : Nat) : ∃ q a b c, N = 1000 * q + 100 * a + 10 * b + c ∧ a < 10 ∧ b < 10 ∧ c < 10 :=
  ⟨N / 1000, N / 100 % 10, N / 10 % 10, N % 10, by omega, by omega, by omega, by omega⟩

theorem dig4 {N q e a b c : Nat} (h : N = 10000 * q + 1000 * e + 100 * a + 10 * b + c) (he : e < 10) (ha : a < 10)
    (hb : b < 10) (hc : c < 10) :
    N / 10000 = q ∧ N / 1000 % 10 = e ∧ N / 100 % 10 = a ∧ N / 10 % 10 = b ∧ N % 10 = c := by omega

/-- The four upper bytes of an image: a byte before the last three digits, and these. -/
theorem imgW_upper {pre : List UInt8} {m N q a b c : Nat} (hpre : pre.length = 8 - (m + 3))
    (h : N = 1000 * q + 100 * a + 10 * b + c) (ha : a < 10) (hb : b < 10) (hc : c < 10) :
    byteAt (imgW pre (m + 3) N) 5 = 48 + a ∧ byteAt (imgW pre (m + 3) N) 6 = 48 + b ∧
      byteAt (imgW pre (m + 3) N) 7 = 48 + c ∧
      hor ((head3 pre m N).map UInt8.toNat) = (imgW pre (m + 3) N).toNat % 2 ^ 32 +
        2 ^ 32 * byteAt (imgW pre (m + 3) N) 4 := by
  obtain ⟨-, d2, d3, d4⟩ := dig3 h ha hb hc
  have e := imgW_three (v := N) hpre
  have hl := hor_head3_lt (v := N) hpre
  rw [d2, d3, d4] at e
  generalize hor ((head3 pre m N).map UInt8.toNat) = A at *
  have hA : A = A % 2 ^ 32 + 2 ^ 32 * (A / 2 ^ 32) := by omega
  obtain ⟨x4, x5, x6, x7, x0⟩ := bytes_of (r := imgW pre (m + 3) N) (lo := A % 2 ^ 32) (a := A / 2 ^ 32)
    (b := 48 + a) (c := 48 + b) (d := 48 + c) (by rw [e]; omega) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
    (by omega) (by omega)
  exact ⟨x5, x6, x7, by rw [x4, x0]; exact hA⟩

/-- An image with the same bytes before the last three digits, from its number. -/
theorem imgW_eq {pre : List UInt8} {m N N' q a b c : Nat} {r' : BitVec 64} (hpre : pre.length = 8 - (m + 3))
    (hq : N / 1000 = q) (h : N' = 1000 * q + 100 * a + 10 * b + c) (ha : a < 10) (hb : b < 10) (hc : c < 10)
    (e : r'.toNat = hor ((head3 pre m N).map UInt8.toNat) + 2 ^ 40 * ((48 + a) + 256 * ((48 + b) + 256 * (48 + c)))) :
    r' = imgW pre (m + 3) N' := by
  obtain ⟨d1, d2, d3, d4⟩ := dig3 h ha hb hc
  apply BitVec.eq_of_toNat_eq
  rw [e, imgW_three (v := N') hpre, d2, d3, d4]
  unfold head3
  rw [d1, hq]

/-- **The step.** The image of an id of 3 to 9 digits becomes the image of the next id. -/
theorem Due.next {n N : Nat} {r r' : BitVec 64} (hn : 3 ≤ n) (h : Due n N r) (hr : nextImg r = some r') :
    Due n (N + 1) r' := by
  cases h with
  | img pre hpre h1 h2 h =>
    subst h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨q, a, b, c, hN, ha, hb, hc⟩ := dig3_ex N
    obtain ⟨b5, b6, b7, hA⟩ := imgW_upper hpre hN ha hb hc
    have hq := (dig3 hN ha hb hc).1
    have hp : (10 : Nat) ^ (m + 3) = 1000 * 10 ^ m := by rw [Nat.pow_add]; omega
    have hqm : q < 10 ^ m := by rw [hp] at h2; omega
    have hup : ∀ x, x < 1000 → 1000 * q + x < 10 ^ (m + 3) := by intro x hx; rw [hp]; omega
    have hlow : ∀ x, 10 ^ (m + 3 - 1) ≤ x → 10 ^ (m + 3 - 1) ≤ x + 1 := fun x hx => Nat.le_succ_of_le hx
    rcases nextImg_num (by omega) (by omega) (by omega) hr with ⟨c7, e⟩ | ⟨c7, c6, e⟩ | ⟨c7, c6, c5, e⟩ | ⟨c7, c6, c5, c4, e⟩
    · rw [b7] at c7
      have hN' : N + 1 = 1000 * q + 100 * a + 10 * b + (c + 1) := by omega
      refine .img pre hpre (hlow _ h1) (by have := hup (100 * a + 10 * b + (c + 1)) (by omega); omega) ?_
      refine imgW_eq hpre hq hN' ha hb (by omega) ?_
      rw [e, b5, b6, b7, hA]
      omega
    · rw [b7] at c7; rw [b6] at c6
      have hN' : N + 1 = 1000 * q + 100 * a + 10 * (b + 1) + 0 := by omega
      refine .img pre hpre (hlow _ h1) (by have := hup (100 * a + 10 * (b + 1) + 0) (by omega); omega) ?_
      refine imgW_eq hpre hq hN' ha (by omega) (by omega) ?_
      rw [e, b5, b6, hA]
      omega
    · rw [b7] at c7; rw [b6] at c6; rw [b5] at c5
      have hN' : N + 1 = 1000 * q + 100 * (a + 1) + 10 * 0 + 0 := by omega
      refine .img pre hpre (hlow _ h1) (by have := hup (100 * (a + 1) + 10 * 0 + 0) (by omega); omega) ?_
      refine imgW_eq hpre hq hN' (by omega) (by omega) (by omega) ?_
      rw [e, b5, hA]
      omega
    · rw [b7] at c7; rw [b6] at c6; rw [b5] at c5
      have hlo : (imgW pre (m + 3) N).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have h4 := byteAt_lt (imgW pre (m + 3) N) 4
      rcases Nat.eq_zero_or_pos m with rfl | hm
      ·
        by_cases h255 : byteAt (imgW pre (0 + 3) N) 4 = 255
        · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of (r := r') (a := 0) (b := 49) (c := 48) (d := 48)
            (by rw [e, h255]) hlo (by decide) (by decide) (by decide) (by decide)
          exact .dead rfl (by omega) (by omega) (by omega) (by omega)
        · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of e hlo (by omega) (by decide) (by decide) (by decide)
          exact .dead rfl (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain ⟨q', d, hq', hd⟩ : ∃ q' d, q = 10 * q' + d ∧ d < 10 := ⟨q / 10, q % 10, by omega, by omega⟩
        have hN4 : N = 10000 * q' + 1000 * d + 100 * a + 10 * b + c := by omega
        obtain ⟨g1, g2, g3, g4, g5⟩ := dig4 hN4 hd ha hb hc
        have f0 := imgW_four (v := N) (m := k) hpre
        have hl4 := hor_head4_lt (v := N) (m := k) hpre
        rw [g2, g3, g4, g5] at f0
        obtain ⟨y4, -, -, -, y0⟩ := bytes_of f0 hl4 (by omega) (by omega) (by omega) (by omega)
        replace y4 : byteAt (imgW pre (k + 1 + 3) N) 4 = 48 + d := y4
        replace y0 : (imgW pre (k + 1 + 3) N).toNat % 2 ^ 32 = hor ((head4 pre k N).map UInt8.toNat) := y0
        rw [y4] at c4 e
        have hN' : N + 1 = 10000 * q' + 1000 * (d + 1) + 100 * 0 + 10 * 0 + 0 := by omega
        obtain ⟨z1, z2, z3, z4, z5⟩ := dig4 hN' (by omega) (by omega) (by omega) (by omega)
        refine .img pre hpre (hlow _ h1) ?_ (BitVec.eq_of_toNat_eq ?_)
        · have hp4 : (10 : Nat) ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ]; omega
          rw [hp4] at hqm
          rw [hp, hp4]
          omega
        · have f1 := imgW_four (v := N + 1) (m := k) hpre
          rw [z2, z3, z4, z5] at f1
          have hh : head4 pre k (N + 1) = head4 pre k N := by unfold head4; rw [z1, g1]
          rw [hh] at f1
          show r'.toNat = (imgW pre (k + 4) (N + 1)).toNat
          rw [e, y0, f1]
          omega
  | dead h3 h4 h5 h6 h7 =>
    have hb4 := byteAt_lt r 4
    have hlo : r.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rcases nextImg_num h5 h6 h7 hr with ⟨c7, e⟩ | ⟨c7, c6, e⟩ | ⟨c7, c6, c5, e⟩ | ⟨c7, c6, c5, c4, e⟩
    · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of e hlo hb4 (by omega) (by omega) (by omega)
      exact .dead h3 (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of e hlo hb4 (by omega) (by omega) (by omega)
      exact .dead h3 (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of e hlo hb4 (by omega) (by omega) (by omega)
      exact .dead h3 (by omega) (by omega) (by omega) (by omega)
    · by_cases h255 : byteAt r 4 = 255
      · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of (r := r') (a := 0) (b := 49) (c := 48) (d := 48)
          (by rw [e, h255]) hlo (by decide) (by decide) (by decide) (by decide)
        exact .dead h3 (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨x4, x5, x6, x7, _⟩ := bytes_of e hlo (by omega) (by decide) (by decide) (by decide)
        exact .dead h3 (by omega) (by omega) (by omega) (by omega)

/-- With nine digits the first digit does not change while the prediction lives. -/
theorem Due.first_nine {N : Nat} {r r' : BitVec 64} (h : Due 9 N r) (hr : nextImg r = some r') :
    (N + 1) / 10 ^ 8 = N / 10 ^ 8 := by
  cases h with
  | dead h3 => omega
  | img pre hpre h1 h2 h =>
    subst h
    have h9 : N % 10000 ≠ 9999 := by
      intro h9
      have hN4 : N = 10000 * (N / 10000) + 1000 * 9 + 100 * 9 + 10 * 9 + 9 := by omega
      obtain ⟨-, g2, g3, g4, g5⟩ := dig4 hN4 (by decide) (by decide) (by decide) (by decide)
      have f0 := imgW_four (v := N) (m := 5) hpre
      have hl4 := hor_head4_lt (v := N) (m := 5) hpre
      rw [g2, g3, g4, g5] at f0
      obtain ⟨y4, y5, y6, y7, -⟩ := bytes_of f0 hl4 (by decide) (by decide) (by decide) (by decide)
      replace y4 : byteAt (imgW pre 9 N) 4 = 57 := y4
      replace y5 : byteAt (imgW pre 9 N) 5 = 57 := y5
      replace y6 : byteAt (imgW pre 9 N) 6 = 57 := y6
      have c9 : cNine.toNat = 57 * 2 ^ 56 := by decide
      have hge : ¬ (imgW pre 9 N).toNat < cNine.toNat := by
        rw [c9]
        have : (imgW pre 9 N).toNat = _ := f0
        omega
      unfold nextImg at hr
      rw [ite_eq_right hge, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hr
      exact absurd hr (by simp)
    omega

/-- The step never touches the low half of the word: a word with a low byte `0` keeps it (no prediction). -/
theorem nextImg_low {r r' : BitVec 64} (hr : nextImg r = some r') : r'.toNat % 256 = r.toNat % 256 := by
  have c0 : cOne.toNat = 2 ^ 56 := by decide
  have c1 : cSum1.toNat = 2 ^ 64 + 2 ^ 48 - 9 * 2 ^ 56 := by decide
  have c2 : cSum2.toNat = 2 ^ 64 + 2 ^ 40 - 9 * 2 ^ 48 - 9 * 2 ^ 56 := by decide
  have c3 : cSum3.toNat = 2 ^ 64 + 2 ^ 32 - 9 * 2 ^ 40 - 9 * 2 ^ 48 - 9 * 2 ^ 56 := by decide
  have key : ∀ c : BitVec 64, c.toNat % 256 = 0 → (r + c).toNat % 256 = r.toNat % 256 := by
    intro c hc
    rw [BitVec.toNat_add]
    omega
  unfold nextImg at hr
  split at hr
  · rw [← Option.some.inj hr]; exact key _ (by rw [c0])
  · split at hr
    · rw [← Option.some.inj hr]; exact key _ (by rw [c1])
    · split at hr
      · rw [← Option.some.inj hr]; exact key _ (by rw [c2])
      · split at hr
        · rw [← Option.some.inj hr]; exact key _ (by rw [c3])
        · exact absurd hr (by simp)

end ConLecheX86.F2.Prove.F1.PsLines2
