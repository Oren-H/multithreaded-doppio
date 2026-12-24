import ConLecheX86.Plain.F2.Prove.F1.PsLines2Open
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Sites
import ConLecheX86.Plain.F2.Prove.F1.PsLines2List
import ConLecheX86.F2.Prove.F1.PsLines2Scan
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.PsLinesLbody

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_app win_prefix win_line win_lend nat_text nlf_bytesU lineInv_in rd_sub)
open ConLecheX86.Prove.F1.PsNat (NatRes)
open ConLecheX86.Prove.F1.PsStr (FastOk)
open ConLecheX86.Prove.F1.Canon (UsText)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The first `J` bytes of line `j` are `P`. -/
structure Pre (x : LsArgs V (withTab W)) (j J : Nat) (P : List UInt8) : Prop where
  win : Win (bytesU x.L) (off x.ls j) P
  len : P.length = J
  nlf : (10 : UInt8) ∉ P

variable {x : LsArgs V (withTab W)} {j J : Nat} {P : List UInt8}

theorem Pre.le (h : Pre x j J P) (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) : J ≤ x.ls[j].length := by
  rw [← h.len]; exact win_prefix hLA hj h.nlf h.win

/-- 64 bytes behind what has been read lie in the lend. -/
theorem Pre.room (h : Pre x j J P) (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) : off x.ls j + J + 64 ≤ x.L.length :=
  in_bytes hLA hj (h.le hLA hj) (Nat.le_refl 64)

theorem Pre.add (h : Pre x j J P) {c : List UInt8} (hw : Win (bytesU x.L) (off x.ls j + J) c) (hc : (10 : UInt8) ∉ c) :
    Pre x j (J + c.length) (P ++ c) where
  win := win_app h.win (by rw [h.len]; exact hw)
  len := by rw [List.length_append, h.len]
  nlf := by simp only [List.mem_append, not_or]; exact ⟨h.nlf, hc⟩

omit [XHost] in
/-- A number known by its image or found in a table is a number's text. -/
theorem NumAt.numberText {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) (hn : n ≤ L.length) :
    ConLeche.Json.NumberText (bytesU (L.take n)) (v : Int) := by
  have hl : (L.take n).length = n := by simp; omega
  have ht : (L.take n ++ [0x2C#8]).take n = L.take n := by rw [List.take_left' hl]
  have h' : NumAt (L.take n ++ [0x2C#8]) n v := ⟨h.pos, by rw [ht]; exact h.bytes, h.lt, h.lead⟩
  have hlen : n < (L.take n ++ [0x2C#8]).length := by simp; omega
  have hget : (L.take n ++ [0x2C#8])[n]'hlen = 0x2C#8 := by
    rw [List.getElem_append_right (by omega)]; simp [hl]
  have hp := h'.resolve hlen (by rw [hget]; decide) (by rw [hget]; decide)
  have := nat_text (by omega) (by rw [ht]; exact h.no_lf) hp
  rwa [ht] at this

theorem Pre.num (h : Pre x j J P) {n v : Nat} (hN : NumAt (x.L.drop (off x.ls j + J)) n v)
    (hn : off x.ls j + J + n ≤ x.L.length) : ∃ sN : List UInt8, Pre x j (J + n) (P ++ sN) ∧ sN.length = n ∧
      ConLeche.Json.NumberText sN (v : Int) := by
  have h4' : n ≤ (x.L.drop (off x.ls j + J)).length := by simp; omega
  have hl : (bytesU ((x.L.drop (off x.ls j + J)).take n)).length = n := by
    simp only [bytesU, List.length_map, List.length_take]; omega
  refine ⟨_, ?_, hl, hN.numberText h4'⟩
  have := h.add (win_lend h4') (nlf_bytesU hN.no_lf)
  rwa [hl] at this

/-- A number read at `J` (`NumRes` of the field). -/
theorem Pre.nat (h : Pre x j J P) (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) {rax rdx : BitVec 64}
    (hN : NumRes (fldA x j J) rax rdx) : ∃ (n v : Nat) (sN : List UInt8), Pre x j (J + n) (P ++ sN) ∧ sN.length = n ∧
      ConLeche.Json.NumberText sN (v : Int) ∧ NumAt (x.L.drop (off x.ls j + J)) n v ∧ v < 10 ^ 19 ∧ rax = BitVec.ofNat 64 v ∧
      rdx = x.base + BitVec.ofNat 64 (off x.ls j + (J + n)) := by
  obtain ⟨n, v, h1, h2, h3, h4, h5⟩ := hN
  have h4' : n ≤ (x.L.drop (off x.ls j + J)).length := h4
  have hr := h.room hLA hj
  rw [List.length_drop] at h4'
  obtain ⟨sN, g1, g2, g3⟩ := h.num (n := n) (v := v) h5 (by omega)
  refine ⟨n, v, sN, g1, g2, g3, h5, h3, h2, ?_⟩
  rw [h1]
  show x.base + BitVec.ofNat 64 (off x.ls j + J) + BitVec.ofNat 64 n = _
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc]

/-- The bytes of plain characters. -/
theorem Pre.fast (h : Pre x j J P) {m : Nat} (hf : FastOk (x.L.drop (off x.ls j + J)) m) (hm : off x.ls j + J + m ≤ x.L.length)
    (hnl : 0x0A#8 ∉ (x.L.drop (off x.ls j + J)).take m) : ∃ (sS : List UInt8) (y : String), Pre x j (J + m) (P ++ sS) ∧ sS.length = m ∧
      ConLeche.Json.StringText (0x22 :: sS ++ [0x22]) y ∧ sS = bytesU ((x.L.drop (off x.ls j + J)).take m) ∧ utf8Bytes y = sS := by
  obtain ⟨cs, hp, hb⟩ := hf
  have h4' : m ≤ (x.L.drop (off x.ls j + J)).length := by simp; omega
  have hl : (bytesU ((x.L.drop (off x.ls j + J)).take m)).length = m := by
    simp only [bytesU, List.length_map, List.length_take]; omega
  refine ⟨_, String.ofList cs, ?_, hl, ?_, rfl, ?_⟩
  · have := h.add (win_lend h4') (nlf_bytesU hnl)
    rwa [hl] at this
  · rw [← hb]
    exact ConLeche.Json.StringText.mk (ConLeche.Json.strChars_flatMap cs hp)
  · have h1 := ConLecheX86.Prove.F1.PsStr.ofList_toUTF8 cs
    rw [String.toUTF8_eq_toByteArray, ConLecheX86.Prove.F1.PsStr.toList_eq] at h1
    rw [← hb]; exact h1

/-- The line is what was read when a line feed follows. -/
theorem Pre.line (h : Pre x j J P) (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length)
    (hw : Win (bytesU x.L) (off x.ls j + J) [10]) : x.ls[j] = P ∧ off x.ls (j + 1) = off x.ls j + J + 1 := by
  have h1 := win_line hLA hj h.nlf (win_app h.win (by rw [h.len]; exact hw))
  refine ⟨h1, ?_⟩
  rw [off_succ hj, h1, h.len]

/-- Two loads of eight bytes that overlap or touch: a text of 8 to 16 bytes. -/
theorem win_two {L : List (BitVec 8)} {o : Nat} (c : List UInt8) {m : Nat} (hm : c.length = m) (h8 : 8 ≤ m) (h16 : m ≤ 16)
    (hl : o + m ≤ L.length) {v1 v2 : BitVec 64} (h1 : wordOfBytes .W64 ((L.drop o).take 8) = v1)
    (h2 : wordOfBytes .W64 ((L.drop (o + (m - 8))).take 8) = v2)
    (e1 : wordOfBytes .W64 ((c.take 8).map UInt8.toBitVec) = v1) (e2 : wordOfBytes .W64 ((c.drop (m - 8)).map UInt8.toBitVec) = v2) :
    Win (bytesU L) o c := by
  have w1 : Win (bytesU L) o (c.take 8) := win_cmp (w := .W64) (n := 8) (by omega) rfl (by simp; omega) h1 e1
  have w2 : Win (bytesU L) (o + (m - 8)) (c.drop (m - 8)) := win_cmp (w := .W64) (n := 8) (by omega) rfl (by simp; omega) h2 e2
  have w3 := ConLecheX86.Prove.F1.PsLines.win_sub w2 (16 - m) (c.drop 8) (by
    rw [List.drop_drop, show m - 8 + (16 - m) = 8 by omega, List.take_length]) (by simp; omega)
  rw [show o + (m - 8) + (16 - m) = o + 8 by omega] at w3
  exact ConLecheX86.Prove.F1.PsLines.win_join c 8 (by omega) w1 w3

/-- Two loads of four bytes that overlap or touch: a text of 4 to 8 bytes. -/
theorem win_two32 {L : List (BitVec 8)} {o : Nat} (c : List UInt8) {m : Nat} (hm : c.length = m) (h8 : 4 ≤ m) (h16 : m ≤ 8)
    (hl : o + m ≤ L.length) {v1 v2 : BitVec 32} (h1 : wordOfBytes .W32 ((L.drop o).take 4) = v1)
    (h2 : wordOfBytes .W32 ((L.drop (o + (m - 4))).take 4) = v2)
    (e1 : wordOfBytes .W32 ((c.take 4).map UInt8.toBitVec) = v1) (e2 : wordOfBytes .W32 ((c.drop (m - 4)).map UInt8.toBitVec) = v2) :
    Win (bytesU L) o c := by
  have w1 : Win (bytesU L) o (c.take 4) := win_cmp (w := .W32) (n := 4) (by omega) rfl (by simp; omega) h1 e1
  have w2 : Win (bytesU L) (o + (m - 4)) (c.drop (m - 4)) := win_cmp (w := .W32) (n := 4) (by omega) rfl (by simp; omega) h2 e2
  have w3 := ConLecheX86.Prove.F1.PsLines.win_sub w2 (8 - m) (c.drop 4) (by
    rw [List.drop_drop, show m - 4 + (8 - m) = 4 by omega, List.take_length]) (by simp; omega)
  rw [show o + (m - 4) + (8 - m) = o + 4 by omega] at w3
  exact ConLecheX86.Prove.F1.PsLines.win_join c 4 (by omega) w1 w3

omit [XHost] in
/-- Ordinary bytes behind plain characters are plain characters. -/
theorem fast_ord {L : List (BitVec 8)} {m : Nat} (h : FastOk L m) : ∀ n : Nat, (hl : m + n ≤ L.length) →
    (∀ i (hi : i < n), ConLecheX86.Prove.F1.Swar.Ord (L[m + i]'(by omega)).toNat) → FastOk L (m + n)
  | 0, _, _ => h
  | n + 1, hl, ho => by
    have h1 := fast_ord h n (by omega) (fun i hi => ho i (by omega))
    obtain ⟨o1, o2, o3, o4⟩ := ho n (by omega)
    obtain ⟨c, hc, he⟩ := ConLecheX86.Prove.F1.PsStr.ascii_plain o1 o2 o3 o4
    have h2 := h1.step (n := 1) hc (by
      rw [he, take1_of_lt (by omega)]
      simp only [bytesU, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      apply UInt8.toBitVec_inj.1
      apply BitVec.eq_of_toNat_eq
      simp)
    rwa [Nat.add_assoc] at h2

omit [XHost] in
/-- No line feed among ordinary bytes. -/
theorem nolf_ord {L : List (BitVec 8)} {m n : Nat} (h : 0x0A#8 ∉ L.take m) (hl : m + n ≤ L.length)
    (ho : ∀ i (hi : i < n), ConLecheX86.Prove.F1.Swar.Ord (L[m + i]'(by omega)).toNat) : 0x0A#8 ∉ L.take (m + n) := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at he
  rw [List.length_take] at hi
  by_cases hlt : i < m
  · exact h (by rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by rw [List.getElem_take]; exact he⟩)
  · have h1 := ho (i - m) (by omega)
    have e : L[m + (i - m)]'(by omega) = L[i]'(by omega) := by congr 1; omega
    rw [e, he] at h1
    exact absurd h1.1 (by decide)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
