import ConLecheX86.Prove.F1.SwarBsr
import ConLecheX86.Prove.F1.Line
import ConLeche.Verify.Scan.Proof.JsonParse
import ConLeche.Verify.Scan.Proof.JsonParseCorrect

open X86WP.Heap

namespace ConLecheX86.Hand.Prove.F1.PsLinesPredict

open ConLecheX86.Prove.F1 (bytesU line)

/-- The eight decimal digits of `w`, the most significant first, as ASCII bytes. -/
def digits8 (w : Nat) : List UInt8 :=
  [w / 10 ^ 7 % 10, w / 10 ^ 6 % 10, w / 10 ^ 5 % 10, w / 10 ^ 4 % 10, w / 10 ^ 3 % 10, w / 10 ^ 2 % 10,
    w / 10 % 10, w % 10].map fun d => UInt8.ofNat (0x30 + d)

def enc8 (w : Nat) : BitVec 64 := X86WP.bswap64 (wordOfBytes .W64 ((digits8 w).map UInt8.toBitVec))

/-- A valid prediction: `r12 = w`, eight digits whose last one is not `0`, and `r13 = enc8 w`. -/
def PredW (r12 r13 : BitVec 64) : Prop :=
  ∃ w, 10 ^ 7 < w ∧ w < 10 ^ 8 ∧ w % 10 ≠ 0 ∧ r12 = BitVec.ofNat 64 w ∧ r13 = enc8 w

/-- The prediction registers: no prediction (`r12` negative) or a valid one. -/
def Pred (r12 r13 : BitVec 64) : Prop := r12.msb = true ∨ PredW r12 r13

/-! ## The digits -/

theorem digits8_length (w : Nat) : (digits8 w).length = 8 := by
  simp [digits8]

/-- The byte `0x30 + d` of a decimal digit `d` is a digit byte. -/
theorem isDigit_ofNat_digit : ∀ d, d < 10 → ConLeche.Json.isDigit (UInt8.ofNat (0x30 + d)) = true := by
  decide

/-- The byte `0x30 + d` of a decimal digit `d` is not LF. -/
theorem ofNat_digit_ne_lf : ∀ d, d < 10 → UInt8.ofNat (0x30 + d) ≠ 10 := by
  decide

/-- An element of `digits8 w` is the byte `0x30 + d` of a decimal digit `d`. -/
theorem mem_digits8 {w : Nat} {c : UInt8} (h : c ∈ digits8 w) : ∃ d, d < 10 ∧ c = UInt8.ofNat (0x30 + d) := by
  unfold digits8 at h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  refine ⟨d, ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)

theorem lf_not_mem_digits8 (w : Nat) : (10 : UInt8) ∉ digits8 w := by
  intro h
  obtain ⟨d, hd, he⟩ := mem_digits8 h
  exact ofNat_digit_ne_lf d hd he.symm

/-- `hor` of a list of bytes, divided by `2^(8k)`, is `hor` of the list without its first `k` bytes. -/
theorem hor_div_pow : ∀ (l : List Nat) (k : Nat), (∀ a ∈ l, a < 256) →
    ConLecheX86.Prove.F1.Swar.hor l / 2 ^ (8 * k) = ConLecheX86.Prove.F1.Swar.hor (l.drop k)
  | l, 0, _ => by simp
  | [], k + 1, _ => by simp [ConLecheX86.Prove.F1.Swar.hor]
  | a :: l, k + 1, h => by
    have ha := h a List.mem_cons_self
    have h1 : ConLecheX86.Prove.F1.Swar.hor (a :: l) / 2 ^ 8 = ConLecheX86.Prove.F1.Swar.hor l := by
      simp only [ConLecheX86.Prove.F1.Swar.hor, Nat.reducePow]; omega
    rw [List.drop_succ_cons, ← hor_div_pow l k (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, h1]

/-- The low byte of `hor` of a list that starts with the byte `a` is `a`. -/
theorem hor_cons_mod (a : BitVec 8) (l : List Nat) :
    ConLecheX86.Prove.F1.Swar.hor (a.toNat :: l) % 256 = a.toNat := by
  have := a.isLt
  simp only [ConLecheX86.Prove.F1.Swar.hor]
  omega

theorem bswap_wob_toNat (l : List (BitVec 8)) (hl : l.length = 8) :
    (X86WP.bswap64 (wordOfBytes .W64 l)).toNat = ConLecheX86.Prove.F1.Swar.hor (l.map BitVec.toNat).reverse := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have hL := ConLecheX86.Prove.F1.Swar.map_toNat_lt (l := [b0, b1, b2, b3, b4, b5, b6, b7])
    rw [ConLecheX86.Prove.F1.Swar.bswap64_toNat, ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl]
    have e1 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 8 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 1) :=
      hor_div_pow _ 1 hL
    have e2 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 16 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 2) :=
      hor_div_pow _ 2 hL
    have e3 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 24 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 3) :=
      hor_div_pow _ 3 hL
    have e4 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 32 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 4) :=
      hor_div_pow _ 4 hL
    have e5 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 40 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 5) :=
      hor_div_pow _ 5 hL
    have e6 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 48 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 6) :=
      hor_div_pow _ 6 hL
    have e7 : ConLecheX86.Prove.F1.Swar.hor ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat) / 2 ^ 56 =
        ConLecheX86.Prove.F1.Swar.hor (([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat).drop 7) :=
      hor_div_pow _ 7 hL
    rw [e1, e2, e3, e4, e5, e6, e7]
    simp only [List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero]
    simp only [hor_cons_mod]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      ConLecheX86.Prove.F1.Swar.hor, Nat.reducePow]
    omega

/-- `hor` is injective on lists of numbers below 256 of the same length. -/
theorem hor_inj : ∀ (l1 l2 : List Nat), l1.length = l2.length → (∀ a ∈ l1, a < 256) → (∀ a ∈ l2, a < 256) →
    ConLecheX86.Prove.F1.Swar.hor l1 = ConLecheX86.Prove.F1.Swar.hor l2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | a :: l1, b :: l2, hl, h1, h2, h => by
    simp only [ConLecheX86.Prove.F1.Swar.hor] at h
    have ha := h1 a List.mem_cons_self
    have hb := h2 b List.mem_cons_self
    have hab : a = b := by omega
    have hr : ConLecheX86.Prove.F1.Swar.hor l1 = ConLecheX86.Prove.F1.Swar.hor l2 := by omega
    rw [hab, hor_inj l1 l2 (by simpa using hl) (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
      (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) hr]

/-- A load whose byte swap is `enc8 w` holds the eight digits of `w`. -/
theorem bytes_of_enc8 {bs : List (BitVec 8)} {w : Nat} (hb : bs.length = 8)
    (h : X86WP.bswap64 (wordOfBytes .W64 bs) = enc8 w) : bytesU bs = digits8 w := by
  have hc : ((digits8 w).map UInt8.toBitVec).length = 8 := by simp [digits8_length]
  have h' := congrArg BitVec.toNat h
  unfold enc8 at h'
  rw [bswap_wob_toNat _ hb, bswap_wob_toNat _ hc] at h'
  have h2 := hor_inj _ _ (by simp [hb, digits8_length])
    (fun a ha => ConLecheX86.Prove.F1.Swar.map_toNat_lt a (List.mem_reverse.1 ha))
    (fun a ha => ConLecheX86.Prove.F1.Swar.map_toNat_lt a (List.mem_reverse.1 ha)) h'
  have h3 := (List.map_inj_right (fun x y hxy => BitVec.eq_of_toNat_eq hxy)).1 (List.reverse_inj.1 h2)
  rw [h3]
  simp [bytesU, List.map_map, Function.comp_def]

theorem enc8_of_bytes {bs : List (BitVec 8)} {w : Nat} (h : bytesU bs = digits8 w) :
    X86WP.bswap64 (wordOfBytes .W64 bs) = enc8 w := by
  have hb : bs = (digits8 w).map UInt8.toBitVec := by
    rw [← h]; simp [bytesU, List.map_map, Function.comp_def]
  rw [hb]; rfl

/-- `enc8 w` as a number: the eight digit bytes of `w`, the last digit the lowest byte. -/
theorem enc8_toNat (w : Nat) : (enc8 w).toNat =
    (0x30 + w % 10) + 256 * ((0x30 + w / 10 % 10) + 256 * ((0x30 + w / 10 ^ 2 % 10) +
      256 * ((0x30 + w / 10 ^ 3 % 10) + 256 * ((0x30 + w / 10 ^ 4 % 10) + 256 * ((0x30 + w / 10 ^ 5 % 10) +
      256 * ((0x30 + w / 10 ^ 6 % 10) + 256 * (0x30 + w / 10 ^ 7 % 10))))))) := by
  unfold enc8
  rw [bswap_wob_toNat _ (by simp [digits8_length])]
  simp only [digits8, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, ConLecheX86.Prove.F1.Swar.hor, UInt8.toNat_toBitVec, UInt8.toNat_ofNat']
  omega

/-- The low byte of `enc8 w` is the last digit. -/
theorem enc8_low (w : Nat) : BitVec.setWidth 8 (enc8 w) = BitVec.ofNat 8 (0x30 + w % 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, enc8_toNat, BitVec.toNat_ofNat]
  omega

/-- The next number, when the last digit is not `9`: the last byte one up. -/
theorem enc8_succ {w : Nat} (h9 : w % 10 ≠ 9) : enc8 w + 1#64 = enc8 (w + 1) := by
  have hq : (w + 1) / 10 = w / 10 := by omega
  have hk : ∀ k, (w + 1) / 10 ^ (k + 1) = w / 10 ^ (k + 1) := by
    intro k
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
  have e2 : (w + 1) / 10 ^ 2 = w / 10 ^ 2 := hk 1
  have e3 : (w + 1) / 10 ^ 3 = w / 10 ^ 3 := hk 2
  have e4 : (w + 1) / 10 ^ 4 = w / 10 ^ 4 := hk 3
  have e5 : (w + 1) / 10 ^ 5 = w / 10 ^ 5 := hk 4
  have e6 : (w + 1) / 10 ^ 6 = w / 10 ^ 6 := hk 5
  have e7 : (w + 1) / 10 ^ 7 = w / 10 ^ 7 := hk 6
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, enc8_toNat, enc8_toNat (w + 1), hq, e2, e3, e4, e5, e6, e7, BitVec.toNat_ofNat]
  omega

/-- The number before, when the last digit is not `0`: the last byte one down. -/
theorem enc8_pred {w : Nat} (h0 : w % 10 ≠ 0) : enc8 w - 1#64 = enc8 (w - 1) := by
  have h9 : (w - 1) % 10 ≠ 9 := by omega
  have e := enc8_succ h9
  have hw : w - 1 + 1 = w := by omega
  rw [hw] at e
  rw [← e, BitVec.add_sub_cancel]

/-! ## The invariant, step by step -/

/-- No prediction. -/
theorem Pred.none {r12 : BitVec 64} (r13 : BitVec 64) (h : r12.msb = true) : Pred r12 r13 := Or.inl h

/-- A valid prediction has a non-negative `r12`. -/
theorem PredW.msb {r12 r13 : BitVec 64} (h : PredW r12 r13) : r12.msb = false := by
  obtain ⟨w, _, h2, _, rfl, _⟩ := h
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]
  omega

/-- After `w` (eight digits, the last not `9`) the prediction is `w + 1` with `enc8 w + 1`. -/
theorem PredW.succ {w : Nat} (h1 : 10 ^ 7 ≤ w) (h2 : w < 10 ^ 8) (h9 : w % 10 ≠ 9) :
    PredW (BitVec.ofNat 64 w + 1#64) (enc8 w + 1#64) := by
  refine ⟨w + 1, by omega, by omega, by omega, ?_, enc8_succ h9⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## con-leche's number reader -/

/-- `digitsValue` from an accumulator `a`: `a` shifted by the list's digits, plus the list's value. -/
theorem foldl_digitsValue (ds : List UInt8) (a : Nat) :
    ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) a = a * 10 ^ ds.length + ConLeche.Json.digitsValue ds := by
  induction ds generalizing a with
  | nil => simp [ConLeche.Json.digitsValue]
  | cons d ds ih =>
    simp only [List.foldl_cons, ConLeche.Json.digitsValue]
    rw [ih, ih (10 * 0 + (d.toNat - 0x30)), List.length_cons, Nat.pow_succ]
    have hm : 10 * a * 10 ^ ds.length = a * (10 ^ ds.length * 10) := by
      rw [Nat.mul_comm 10 a, Nat.mul_assoc, Nat.mul_comm 10]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [Nat.add_mul, hm]
    omega

/-- A run of decimal digits of length `k` has a value below `10^k`. -/
theorem digitsValue_lt : ∀ ds : List UInt8, (∀ c ∈ ds, ConLeche.Json.IsDigit c) →
    ConLeche.Json.digitsValue ds < 10 ^ ds.length
  | [], _ => by simp [ConLeche.Json.digitsValue]
  | d :: ds, h => by
    have hd := h d List.mem_cons_self
    have ih := digitsValue_lt ds (fun c hc => h c (List.mem_cons_of_mem _ hc))
    unfold ConLeche.Json.IsDigit at hd
    have hd9 : d.toNat - 0x30 ≤ 9 := by
      have := hd.2; rw [UInt8.le_iff_toNat_le] at this; simp at this; omega
    have e := foldl_digitsValue ds (10 * 0 + (d.toNat - 0x30))
    have hm : (d.toNat - 0x30) * 10 ^ ds.length ≤ 9 * 10 ^ ds.length := Nat.mul_le_mul_right _ hd9
    simp only [ConLeche.Json.digitsValue, List.foldl_cons, List.length_cons, Nat.pow_succ] at e ⊢
    rw [e]
    simp only [Nat.mul_zero, Nat.zero_add]
    unfold ConLeche.Json.digitsValue at ih
    omega

/-- A list that starts with a digit byte other than `0` has a value of at least `10^k`, `k` the length of the
rest. -/
theorem digitsValue_ge {d : UInt8} {ds : List UInt8} (hd : 0x31 ≤ d) :
    10 ^ ds.length ≤ ConLeche.Json.digitsValue (d :: ds) := by
  have e := foldl_digitsValue ds (10 * 0 + (d.toNat - 0x30))
  have hd1 : 1 ≤ d.toNat - 0x30 := by
    rw [UInt8.le_iff_toNat_le] at hd; simp at hd; omega
  have hm : 1 * 10 ^ ds.length ≤ (d.toNat - 0x30) * 10 ^ ds.length := Nat.mul_le_mul_right _ hd1
  simp only [ConLeche.Json.digitsValue, List.foldl_cons] at e ⊢
  rw [e]
  simp only [Nat.mul_zero, Nat.zero_add]
  omega

/-- Eight decimal digits are the `digits8` of their value. -/
theorem digits8_digitsValue {s : List UInt8} (hl : s.length = 8) (hs : ∀ c ∈ s, ConLeche.Json.IsDigit c) :
    digits8 (ConLeche.Json.digitsValue s) = s := by
  match s, hl with
  | [c0, c1, c2, c3, c4, c5, c6, c7], _ =>
    have h0 := hs c0 (by simp)
    have h1 := hs c1 (by simp)
    have h2 := hs c2 (by simp)
    have h3 := hs c3 (by simp)
    have h4 := hs c4 (by simp)
    have h5 := hs c5 (by simp)
    have h6 := hs c6 (by simp)
    have h7 := hs c7 (by simp)
    simp only [ConLeche.Json.IsDigit, UInt8.le_iff_toNat_le] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [digits8, ConLeche.Json.digitsValue, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat', and_true]
    simp at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- An `int` of con-leche's grammar whose value has eight digits is the `digits8` of its value. -/
theorem intText_eight {s : List UInt8} {v : Nat} (hs : ConLeche.Json.IntText s v) (h1 : 10 ^ 7 ≤ v)
    (h2 : v < 10 ^ 8) : s.length = 8 ∧ s = digits8 v := by
  cases hs with
  | zero => simp at h1
  | @digits d ds hd1 hd2 hds =>
    have hall : ∀ c ∈ d :: ds, ConLeche.Json.IsDigit c := by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨by u8omega, hd2⟩
      · exact hds c hc
    have hlt := digitsValue_lt (d :: ds) hall
    have hge := digitsValue_ge (ds := ds) hd1
    rw [List.length_cons] at hlt
    have hlen : ds.length = 7 := by
      rcases Nat.lt_trichotomy ds.length 7 with hl | hl | hl
      · have : 10 ^ (ds.length + 1) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · exact hl
      · have : 10 ^ 8 ≤ 10 ^ ds.length := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    exact ⟨by simp [hlen], (digits8_digitsValue (by simp [hlen]) hall).symm⟩

/-- A number of eight digits read by con-leche is its value's `digits8`, and the reader leaves the rest. -/
theorem parse_miss {l r : List UInt8} {v : Nat} (h : ConLeche.Json.parseNumber l = some ((v : Int), r))
    (h1 : 10 ^ 7 ≤ v) (h2 : v < 10 ^ 8) : 8 ≤ l.length ∧ l.take 8 = digits8 v ∧ r = l.drop 8 := by
  obtain ⟨s, rfl, hs, _⟩ := ConLeche.Json.parseNumber_sound h
  have key : s.length = 8 ∧ s = digits8 v := by
    generalize hz : (v : Int) = z at hs
    cases hs with
    | neg hi => omega
    | @nonneg _ n hi =>
      have hn : n = v := by omega
      subst hn
      exact intText_eight hi h1 h2
  obtain ⟨hlen, hsd⟩ := key
  refine ⟨by simp [hlen], ?_, ?_⟩
  · rw [List.take_left' hlen, hsd]
  · rw [List.drop_left' hlen]

/-- The `n` decimal digits of `v`, the most significant first, as ASCII bytes. -/
def digitsN (n v : Nat) : List UInt8 :=
  (List.range n).reverse.map fun i => UInt8.ofNat (0x30 + v / 10 ^ i % 10)

/-- The `n + 1` digits of `v`: the digit of `10^n` first, then the `n` digits. -/
theorem digitsN_succ (n v : Nat) :
    digitsN (n + 1) v = UInt8.ofNat (0x30 + v / 10 ^ n % 10) :: digitsN n v := by
  simp only [digitsN, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons]

/-- `digitsN n v` has `n` bytes. -/
theorem digitsN_length (n v : Nat) : (digitsN n v).length = n := by
  simp [digitsN]

/-- The `n + 1` digits of `v`: the `n` digits of `v / 10`, then the last digit. -/
theorem digitsN_snoc : ∀ (n v : Nat),
    digitsN (n + 1) v = digitsN n (v / 10) ++ [UInt8.ofNat (0x30 + v % 10)]
  | 0, v => by simp [digitsN]
  | n + 1, v => by
    rw [digitsN_succ, digitsN_snoc n v, digitsN_succ (n := n) (v := v / 10)]
    have e : v / 10 ^ (n + 1) = v / 10 / 10 ^ n := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [e]
    rfl

/-- An element of `digitsN n v` is the byte `0x30 + d` of a decimal digit `d`. -/
theorem mem_digitsN {n v : Nat} {c : UInt8} (h : c ∈ digitsN n v) :
    ∃ d, d < 10 ∧ c = UInt8.ofNat (0x30 + d) := by
  unfold digitsN at h
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
  exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩

/-- Every byte of `digitsN n v` is a decimal digit. -/
theorem isDigit_of_mem_digitsN {n v : Nat} {c : UInt8} (h : c ∈ digitsN n v) : ConLeche.Json.IsDigit c := by
  obtain ⟨d, hd, rfl⟩ := mem_digitsN h
  exact (ConLeche.Json.isDigit_iff _).1 (isDigit_ofNat_digit d hd)

/-- LF is not a byte of `digitsN n v`. -/
theorem lf_not_mem_digitsN (n v : Nat) : (10 : UInt8) ∉ digitsN n v := by
  intro h
  obtain ⟨d, hd, he⟩ := mem_digitsN h
  exact ofNat_digit_ne_lf d hd he.symm

/-- `digitsValue` of a list and one more byte: ten times the list's value, plus the byte's digit. -/
theorem digitsValue_snoc (ds : List UInt8) (c : UInt8) :
    ConLeche.Json.digitsValue (ds ++ [c]) = 10 * ConLeche.Json.digitsValue ds + (c.toNat - 0x30) := by
  simp only [ConLeche.Json.digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `digitsN n v` read as decimal digits is `v` modulo `10^n`. -/
theorem digitsValue_digitsN : ∀ (n v : Nat), ConLeche.Json.digitsValue (digitsN n v) = v % 10 ^ n
  | 0, v => by simp [digitsN, ConLeche.Json.digitsValue, Nat.mod_one]
  | n + 1, v => by
    rw [digitsN_snoc, digitsValue_snoc, digitsValue_digitsN n, UInt8.toNat_ofNat']
    have hd : v % 10 < 10 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega : 0x30 + v % 10 < 2 ^ 8), Nat.pow_succ', Nat.mod_mul]
    omega

/-- A run of `n` decimal digits is the `digitsN n` of its value. -/
theorem digitsN_digitsValue : ∀ (n : Nat) (s : List UInt8), s.length = n → (∀ c ∈ s, ConLeche.Json.IsDigit c) →
    digitsN n (ConLeche.Json.digitsValue s) = s
  | 0, s, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; rfl
  | n + 1, s, hl, hs => by
    have hne : s ≠ [] := by intro h; simp [h] at hl
    obtain ⟨t, c, rfl⟩ : ∃ t c, s = t ++ [c] :=
      ⟨s.dropLast, s.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have ht : t.length = n := by simp at hl; omega
    have hc := hs c (by simp)
    have hts : ∀ c ∈ t, ConLeche.Json.IsDigit c := fun c' hc' => hs c' (by simp [hc'])
    unfold ConLeche.Json.IsDigit at hc
    have hc1 : 0x30 ≤ c.toNat := by have := hc.1; rw [UInt8.le_iff_toNat_le] at this; simpa using this
    have hc2 : c.toNat ≤ 0x39 := by have := hc.2; rw [UInt8.le_iff_toNat_le] at this; simpa using this
    rw [digitsN_snoc, digitsValue_snoc]
    have e1 : (10 * ConLeche.Json.digitsValue t + (c.toNat - 0x30)) / 10 = ConLeche.Json.digitsValue t := by
      omega
    have e2 : (10 * ConLeche.Json.digitsValue t + (c.toNat - 0x30)) % 10 = c.toNat - 0x30 := by omega
    rw [e1, e2, digitsN_digitsValue n t ht hts]
    congr 2
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_ofNat']
    omega

/-- The digits of eight digits are `digits8`. -/
theorem digitsN_eight (v : Nat) : digitsN 8 v = digits8 v := by
  simp only [show (8 : Nat) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, digitsN_succ]
  simp [digitsN, digits8]

/-- The first of the `n` digits of `v`, `10^(n-1) ≤ v < 10^n`, is a digit byte other than `0`. -/
theorem digitsN_head {n v : Nat} (hn : 1 ≤ n) (h1 : 10 ^ (n - 1) ≤ v) (h2 : v < 10 ^ n) :
    digitsN n v = UInt8.ofNat (0x30 + v / 10 ^ (n - 1)) :: digitsN (n - 1) v ∧ 1 ≤ v / 10 ^ (n - 1) ∧
      v / 10 ^ (n - 1) < 10 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  have hp : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ 10 m
  have hpos : 0 < 10 ^ m := Nat.pow_pos (by decide)
  have hq1 : 1 ≤ v / 10 ^ m := (Nat.le_div_iff_mul_le hpos).2 (by omega)
  have hq2 : v / 10 ^ m < 10 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  refine ⟨?_, hq1, hq2⟩
  rw [digitsN_succ, Nat.mod_eq_of_lt hq2]

/-- The digits of `v` (`n ≥ 1` of them, `10^(n-1) ≤ v < 10^n`) are an `int` of con-leche's grammar with the
value `v`. -/
theorem intText_digitsN {n v : Nat} (hn : 1 ≤ n) (h1 : 10 ^ (n - 1) ≤ v) (h2 : v < 10 ^ n) :
    ConLeche.Json.IntText (digitsN n v) v := by
  obtain ⟨e, hq1, hq2⟩ := digitsN_head hn h1 h2
  have hv : ConLeche.Json.digitsValue (digitsN n v) = v := by
    rw [digitsValue_digitsN, Nat.mod_eq_of_lt h2]
  have key := ConLeche.Json.IntText.digits (d := UInt8.ofNat (0x30 + v / 10 ^ (n - 1)))
    (ds := digitsN (n - 1) v) (by rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat']; simp; omega)
    (by rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat']; simp; omega)
    (fun c hc => isDigit_of_mem_digitsN hc)
  rw [← e, hv] at key
  exact key

/-- The `n` digits of an `n`-digit `v`, then a byte that is no digit: con-leche reads `v`. -/
theorem parse_hitN {l : List UInt8} {n v : Nat} (hn : 1 ≤ n) (h1 : 10 ^ (n - 1) ≤ v) (h2 : v < 10 ^ n)
    (hn' : l.take n = digitsN n v) (hlen : n < l.length) (hc : ConLeche.Json.isDigit (l[n]'hlen) = false) :
    ConLeche.Json.parseNumber l = some ((v : Int), l.drop n) := by
  have hl : l = digitsN n v ++ l.drop n := by rw [← hn', List.take_append_drop]
  have hr : ConLeche.Json.NoDigitHead (l.drop n) := by
    intro c hm hdc
    rw [List.head?_drop, List.getElem?_eq_getElem hlen] at hm
    have hce : l[n] = c := Option.some.inj (Option.mem_def.1 hm)
    rw [← hce, ← ConLeche.Json.isDigit_iff] at hdc
    rw [hdc] at hc
    exact Bool.noConfusion hc
  have e := ConLeche.Json.parseNumber_complete (.nonneg (intText_digitsN hn h1 h2)) hr
  rw [← hl] at e
  exact e

/-- A prediction's hit at an id field: the `n` bytes there (`n` from 3 to 9) are the digits of `v`, of `n` digits. -/
def HitN (L : List (BitVec 8)) (n v : Nat) : Prop :=
  3 ≤ n ∧ n ≤ 9 ∧ bytesU (L.take n) = digitsN n v ∧ 10 ^ (n - 1) ≤ v ∧ v < 10 ^ n

/-- What an id site leaves at its join: a number con-leche reads from the field (`v`, the line from `n` on), or a
prediction's hit (`HitN`: the digits of `v` at the field, a byte that is no digit still to be seen at `n`). -/
def NumOrHit (L : List (BitVec 8)) (n v : Nat) : Prop :=
  ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n) ∨ HitN L n v

/-- The eight-digit prediction's hit is a hit. -/
theorem HitN.of8 {L : List (BitVec 8)} {v : Nat} (hb : bytesU (L.take 8) = digits8 v) (h1 : 10 ^ 7 ≤ v)
    (h2 : v < 10 ^ 8) : HitN L 8 v :=
  ⟨by decide, by decide, by rw [digitsN_eight]; exact hb, h1, h2⟩

/-- A hit followed by a byte that is neither a digit nor LF is a number con-leche reads. -/
theorem HitN.resolve {L : List (BitVec 8)} {n v : Nat} (h : HitN L n v) (hlen : n < L.length)
    (hc : ConLeche.Json.isDigit (UInt8.ofBitVec (L[n]'hlen)) = false) (hnl : L[n]'hlen ≠ 0x0A#8) :
    ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n) := by
  obtain ⟨hn1, _, hb, h1, h2⟩ := h
  have hno : 0x0A#8 ∉ L.take n := by
    intro hm
    apply lf_not_mem_digitsN n v
    rw [← hb]
    exact List.mem_map_of_mem hm
  have hne : ∀ j (hj : j < n + 1), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    by_cases hjn : j = n
    · subst hjn; exact hnl he
    · apply hno
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩
  have hsplit := ConLecheX86.Prove.F1.line_drop (k := n + 1) (by omega) hne
  have hlen' : n < (line L).length := by
    rw [hsplit, List.length_append, ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hget : (line L)[n]? = some (UInt8.ofBitVec L[n]) := by
    rw [hsplit, List.getElem?_append_left (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega)]
    simp [bytesU]
  have hget' : (line L)[n]'hlen' = UInt8.ofBitVec L[n] := by
    rw [List.getElem?_eq_getElem hlen'] at hget; exact Option.some.inj hget
  have htake : (line L).take n = digitsN n v := by
    rw [hsplit, List.take_append_of_le_length (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega),
      ← hb]
    simp [bytesU, List.take_take]
  exact parse_hitN (by omega) h1 h2 htake hlen' (by rw [hget']; exact hc)

/-- A hit has no LF among its bytes. -/
theorem HitN.no_lf {L : List (BitVec 8)} {n v : Nat} (h : HitN L n v) : 0x0A#8 ∉ L.take n := by
  intro hm
  apply lf_not_mem_digitsN n v
  rw [← h.2.2.1]
  exact List.mem_map_of_mem hm

/-- No LF among the first `n` bytes: each of them is not LF. -/
theorem ne_lf_of_not_mem_take {L : List (BitVec 8)} {n : Nat} (hn : n ≤ L.length) (h : 0x0A#8 ∉ L.take n) :
    ∀ j (hj : j < n), L[j]'(by omega) ≠ 0x0A#8 := by
  intro j hj he
  apply h
  rw [List.mem_iff_getElem]
  exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩

/-- A number or a hit, followed by a byte that is neither a digit nor LF, is a number con-leche reads. -/
theorem NumOrHit.resolve {L : List (BitVec 8)} {n v : Nat} (h : NumOrHit L n v) (hlen : n < L.length)
    (hc : ConLeche.Json.isDigit (UInt8.ofBitVec (L[n]'hlen)) = false) (hnl : L[n]'hlen ≠ 0x0A#8) :
    ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n) :=
  h.elim id fun h => h.resolve hlen hc hnl

/-- A hit has no LF among its eight bytes. -/
theorem lf_not_mem_take8 {L : List (BitVec 8)} {w : Nat} (h : bytesU (L.take 8) = digits8 w) :
    0x0A#8 ∉ L.take 8 := by
  intro hm
  apply lf_not_mem_digits8 w
  rw [← h]
  exact List.mem_map_of_mem hm

/-- A number of eight digits read at the field `L` (pf_nat's `NatRes` facts): its `n` is 8 and its bytes are
`digits8 v`. -/
theorem take8_of_parse {L : List (BitVec 8)} {n v : Nat} (hn : n ≤ L.length) (hno : 0x0A#8 ∉ L.take n)
    (hp : ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n)) (h1 : 10 ^ 7 ≤ v)
    (h2 : v < 10 ^ 8) : n = 8 ∧ bytesU (L.take 8) = digits8 v := by
  obtain ⟨hl8, ht, hr⟩ := parse_miss hp h1 h2
  have hsplit := ConLecheX86.Prove.F1.line_drop hn (ne_lf_of_not_mem_take hn hno)
  have hnl : n ≤ (line L).length := by
    rw [hsplit, List.length_append, ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hn8 : n = 8 := by
    have := congrArg List.length hr
    simp only [List.length_drop] at this
    omega
  subst hn8
  refine ⟨rfl, ?_⟩
  rw [← ht, hsplit, List.take_left' (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega)]

end ConLecheX86.Hand.Prove.F1.PsLinesPredict
