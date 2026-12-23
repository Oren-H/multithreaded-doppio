import ConLecheX86.Prove.F1.SwarBsr

open Kraken.X64

namespace ConLecheX86.Prove.F1.Swar

open X86WP.Heap

/-- An ordinary byte of a name's text. -/
def Ord (b : Nat) : Prop := 32 ≤ b ∧ b < 128 ∧ b ≠ 34 ∧ b ≠ 92

instance (b : Nat) : Decidable (Ord b) := by unfold Ord; infer_instance

def rep (c : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => c + 256 * rep c L

def markS (L w : Nat) : Nat :=
  ((2 ^ (8 * L) - 1 - (((rep 96 L + w) % 2 ^ (8 * L) &&& ((rep 34 L ^^^ w) + rep 127 L) % 2 ^ (8 * L)) &&&
    ((rep 92 L ^^^ w) + rep 127 L) % 2 ^ (8 * L))) ||| w) &&& rep 128 L

def mark1 (b : Nat) : Nat :=
  ((255 - (((96 + b) % 256 &&& ((34 ^^^ b) + 127) % 256) &&& ((92 ^^^ b) + 127) % 256)) ||| b) &&& 128

theorem mark1_ord : ∀ b : Fin 256, Ord b.val → mark1 b.val = 0 ∧ 96 + b.val < 256 ∧ (34 ^^^ b.val) + 127 < 256 ∧
    (92 ^^^ b.val) + 127 < 256 := by decide +kernel

theorem mark1_stop : ∀ b : Fin 256, ¬ Ord b.val → mark1 b.val = 128 := by decide +kernel

theorem lane_add {a c A C L : Nat} : (a + 256 * A + (c + 256 * C)) % 2 ^ (8 * (L + 1)) =
    (a + c) % 256 + 256 * ((A + C + (a + c) / 256) % 2 ^ (8 * L)) := by
  have h : a + 256 * A + (c + 256 * C) = (a + c) % 256 + 256 * (A + C + (a + c) / 256) := by omega
  rw [h]
  exact mod_cons _ _ (Nat.mod_lt _ (by decide))

theorem lane_not {a A L : Nat} (ha : a < 256) (hA : A < 2 ^ (8 * L)) :
    2 ^ (8 * (L + 1)) - 1 - (a + 256 * A) = (255 - a) + 256 * (2 ^ (8 * L) - 1 - A) := by
  have : 2 ^ (8 * (L + 1)) = 256 * 2 ^ (8 * L) := by
    rw [show 8 * (L + 1) = 8 * L + 8 by omega, Nat.pow_add]; omega
  omega

theorem markS_cons {b w L : Nat} (hb : b < 256) :
    ∃ R, markS (L + 1) (b + 256 * w) = mark1 b + 256 * R ∧ (Ord b → R = markS L w) := by
  have hx : ∀ c, c < 256 → rep c (L + 1) ^^^ (b + 256 * w) = (c ^^^ b) + 256 * (rep c L ^^^ w) := by
    intro c hc; exact xor256 _ _ hc hb
  have hxl : ∀ c, c < 256 → c ^^^ b < 256 := fun c hc => Nat.xor_lt_two_pow (n := 8) hc hb
  have hpos : 0 < 2 ^ (8 * L) := Nat.two_pow_pos _
  refine ⟨((2 ^ (8 * L) - 1 - (((rep 96 L + w + (96 + b) / 256) % 2 ^ (8 * L) &&&
      ((rep 34 L ^^^ w) + rep 127 L + ((34 ^^^ b) + 127) / 256) % 2 ^ (8 * L)) &&&
      ((rep 92 L ^^^ w) + rep 127 L + ((92 ^^^ b) + 127) / 256) % 2 ^ (8 * L))) ||| w) &&& rep 128 L, ?_, ?_⟩
  · unfold markS mark1
    rw [hx 34 (by decide), hx 92 (by decide)]
    simp only [rep]
    rw [lane_add, lane_add, lane_add, and256 _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      and256 _ _ (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))) (Nat.mod_lt _ (by decide)),
      lane_not (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))))
        (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ hpos))),
      or256 _ _ (by omega) hb, and256 _ _ (or_lt256 (by omega) hb) (by decide)]
  · intro ho
    obtain ⟨-, h1, h2, h3⟩ := mark1_ord ⟨b, hb⟩ ho
    simp only at h1 h2 h3
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3]
    rfl

theorem markS_ord : ∀ l : List Nat, (∀ b ∈ l, b < 256) → (∀ b ∈ l, Ord b) → markS l.length (hor l) = 0
  | [], _, _ => by decide
  | b :: l, hl, ho => by
    obtain ⟨R, h1, h2⟩ := markS_cons (w := hor l) (L := l.length) (hl b (by simp))
    rw [List.length_cons, hor, h1, h2 (ho b (by simp)),
      markS_ord l (fun c hc => hl c (by simp [hc])) (fun c hc => ho c (by simp [hc])),
      (mark1_ord ⟨b, hl b (by simp)⟩ (ho b (by simp))).1]

theorem markS_first : ∀ (pre : List Nat) (d : Nat) (rest : List Nat), (∀ b ∈ pre, b < 256) → (∀ b ∈ pre, Ord b) → d < 256 →
    ¬ Ord d → ∃ R, markS (pre ++ d :: rest).length (hor (pre ++ d :: rest)) = 2 ^ (8 * pre.length) * (128 + 256 * R)
  | [], d, rest, _, _, hd, hs => by
    obtain ⟨R, h1, -⟩ := markS_cons (w := hor rest) (L := rest.length) hd
    exact ⟨R, by rw [List.nil_append, List.length_cons, hor, h1, mark1_stop ⟨d, hd⟩ hs]; simp⟩
  | b :: pre, d, rest, hl, ho, hd, hs => by
    obtain ⟨R, hR⟩ := markS_first pre d rest (fun c hc => hl c (by simp [hc])) (fun c hc => ho c (by simp [hc])) hd hs
    obtain ⟨R', h1, h2⟩ := markS_cons (w := hor (pre ++ d :: rest)) (L := (pre ++ d :: rest).length) (hl b (by simp))
    refine ⟨R, ?_⟩
    rw [List.cons_append, List.length_cons, hor, h1, h2 (ho b (by simp)), hR,
      (mark1_ord ⟨b, hl b (by simp)⟩ (ho b (by simp))).1, List.length_cons,
      show 8 * (pre.length + 1) = 8 * pre.length + 8 by omega, Nat.pow_add, Nat.zero_add, ← Nat.mul_assoc,
      Nat.mul_comm 256 (2 ^ (8 * pre.length))]

/-! ## The word of the code -/

/-- The word the code tests. -/
def scanMark (w : BitVec 64) : BitVec 64 :=
  (~~~((w + 6944656592455360608#64 &&& (2459565876494606882#64 ^^^ w) + 9187201950435737471#64) &&&
    (6655295901103053916#64 ^^^ w) + 9187201950435737471#64) ||| w) &&& 9259542123273814144#64

theorem scanMark_toNat (w : BitVec 64) : (scanMark w).toNat = markS 8 w.toNat := by
  unfold scanMark markS
  rw [BitVec.add_comm w, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_xor]
  rfl

variable {bs : List (BitVec 8)}

/-- **All eight bytes are ordinary: the word is 0.** -/
theorem scanMark_zero (h8 : bs.length = 8) (ho : ∀ b ∈ bs, Ord b.toNat) : scanMark (wordOfBytes .W64 bs) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [scanMark_toNat, wob_toNat _ h8, BitVec.toNat_zero]
  have h := markS_ord (bs.map BitVec.toNat) (fun a ha => map_toNat_lt a ha)
    (fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact ho b hb)
  rwa [List.length_map, h8] at h

/-- The first byte that is not ordinary, at `n`. -/
theorem scanMark_first (h8 : bs.length = 8) {n : Nat} (hn : n < 8) (ho : ∀ i (hi : i < n), Ord (bs[i]'(by omega)).toNat)
    (hs : ¬ Ord (bs[n]'(by omega)).toNat) : ∃ R, (scanMark (wordOfBytes .W64 bs)).toNat = 2 ^ (8 * n) * (128 + 256 * R) := by
  have hsplit : bs = bs.take n ++ bs[n] :: bs.drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have hm : bs.map BitVec.toNat = (bs.take n).map BitVec.toNat ++ (bs[n]'(by omega)).toNat :: (bs.drop (n + 1)).map BitVec.toNat := by
    conv => lhs; rw [hsplit]
    rw [List.map_append, List.map_cons]
  obtain ⟨R, hR⟩ := markS_first ((bs.take n).map BitVec.toNat) (bs[n]'(by omega)).toNat ((bs.drop (n + 1)).map BitVec.toNat)
    (fun a ha => map_toNat_lt a ha) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_take]
      exact ho i (by simp at hi; omega)) (bs[n]'(by omega)).isLt hs
  refine ⟨R, ?_⟩
  rw [← hm, List.length_map, h8, List.length_map, List.length_take, Nat.min_eq_left (by omega)] at hR
  rw [scanMark_toNat, wob_toNat _ h8, hR]

/-- Eight ordinary bytes, or a first one that is not. -/
theorem ord_first (h8 : bs.length = 8) : (∀ i (hi : i < 8), Ord (bs[i]'(by omega)).toNat) ∨
    ∃ n, ∃ hn : n < 8, (∀ i (hi : i < n), Ord (bs[i]'(by omega)).toNat) ∧ ¬ Ord (bs[n]'(by omega)).toNat := by
  have h : ∀ n, n ≤ 8 → (∀ i (hi : i < n) (h8 : i < 8), Ord (bs[i]'(by omega)).toNat) ∨
      ∃ n, ∃ hn : n < 8, (∀ i (hi : i < n), Ord (bs[i]'(by omega)).toNat) ∧ ¬ Ord (bs[n]'(by omega)).toNat := by
    intro n
    induction n with
    | zero => intro _; exact Or.inl fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · by_cases ho : Ord (bs[n]'(by omega)).toNat
        · refine Or.inl fun i hi h8 => ?_
          rcases Nat.lt_or_ge i n with hlt | hge
          · exact h i hlt h8
          · have : i = n := by omega
            subst this; exact ho
        · exact Or.inr ⟨n, by omega, fun i hi => h i hi (by omega), ho⟩
      · exact Or.inr h
  rcases h 8 (Nat.le_refl 8) with h | h
  · exact Or.inl fun i hi => h i hi hi
  · exact Or.inr h

/-- `bswap` of a word whose lowest mark is in byte `n`. -/
theorem bswap_first_bounds {m : BitVec 64} {n R : Nat} (hn : n < 8) (hR : m.toNat = 2 ^ (8 * n) * (128 + 256 * R)) :
    2 ^ (63 - 8 * n) ≤ (X86WP.bswap64 m).toNat ∧ (X86WP.bswap64 m).toNat < 2 ^ (63 - 8 * n + 1) := by
  have hlt := m.isLt
  rw [bswap64_toNat, hR]
  rw [hR] at hlt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  all_goals (simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hlt ⊢; omega)

/-- **The number of ordinary bytes before the stop**: `bswapq; bsrq; xorl $63; shrl $3`. -/
theorem scan_pos {m : BitVec 64} {n R : Nat} (hn : n < 8) (hR : m.toNat = 2 ^ (8 * n) * (128 + 256 * R)) :
    X86WP.bswap64 m ≠ 0#64 ∧
      BitVec.setWidth 64 ((BitVec.setWidth 32 (63#64 - (X86WP.bswap64 m).clz) ^^^ 63#32) >>> 3) = BitVec.ofNat 64 n := by
  have hb := bswap_first_bounds hn hR
  have hp := Nat.two_pow_pos (63 - 8 * n)
  have hnz : (X86WP.bswap64 m).toNat ≠ 0 := by omega
  have hne : X86WP.bswap64 m ≠ 0#64 := by intro h; rw [h] at hnz; exact hnz rfl
  refine ⟨hne, advance8 ?_ hn⟩
  have hlog : Nat.log2 (X86WP.bswap64 m).toNat = 63 - 8 * n := (Nat.log2_eq_iff hnz).2 hb
  have hv : 63#64 - (X86WP.bswap64 m).clz = BitVec.ofNat 64 (63 - 8 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [bsr_toNat' hne, hlog, BitVec.toNat_ofNat]
    omega
  rw [hv]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  all_goals decide

end ConLecheX86.Prove.F1.Swar
