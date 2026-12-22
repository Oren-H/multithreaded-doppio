import ConLecheX86.Hand.Prove.F1.PsLinesPredict

open X86WP.Heap SepProp

namespace ConLecheX86.Hand.Prove.F1.PsLinesPred2

open ConLecheX86.Prove.F1 (bytesU line)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN HitN)

/-- The eight bytes that end at the last of the digits, after the bytes `pre`: for `n ≤ 7` the bytes are
`pre ++ digitsN n v` (`pre` of `8 - n` bytes), for `n = 9` the last eight digits. -/
def win8 (pre : List UInt8) (n v : Nat) : List UInt8 :=
  (pre ++ digitsN n v).drop (pre.length + n - 8)

def Pred2V (img : BitVec 64) (val : BitVec 32) (fb : BitVec 8) (off : BitVec 64) : Prop :=
  ∃ (v n : Nat) (pre : List UInt8), 3 ≤ n ∧ n ≤ 9 ∧ n ≠ 8 ∧ 10 ^ (n - 1) ≤ v ∧ v < 10 ^ n ∧ pre.length = 8 - n ∧
    val = BitVec.ofNat 32 v ∧ off = BitVec.ofNat 64 n - 8#64 ∧ fb = ((digitsN n v).headD 0).toBitVec ∧
    img = X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec))

/-- The second prediction: none (`img = 0`, `off = 0` and `fb` not `0`, which no field matches) or a valid one. -/
def Pred2 (img : BitVec 64) (val : BitVec 32) (fb : BitVec 8) (off : BitVec 64) : Prop :=
  (img = 0#64 ∧ off = 0#64 ∧ fb ≠ 0#8) ∨ Pred2V img val fb off

/-- The three locals at `r` (the stack pointer in the line loop): the cells and the invariant. -/
def P2Cells (r : BitVec 64) : SepProp :=
  sepExists fun img : BitVec 64 => sepExists fun val : BitVec 32 => sepExists fun fb : BitVec 8 =>
    sepExists fun off : BitVec 64 =>
      ⌜Pred2 img val fb off⌝ ∗ (r ↦₆₄ img) ∗ ((r + 8#64) ↦₃₂ val) ∗ ((r + 12#64) ↦₈ fb) ∗
        memRegion (r + 13#64) 3 ∗ ((r + 16#64) ↦₆₄ off)

/-! ## Bytes, words and digits -/

theorem img_toNat (l : List UInt8) (hl : l.length = 8) :
    (X86WP.bswap64 (wordOfBytes .W64 (l.map UInt8.toBitVec))).toNat =
      ConLecheX86.Prove.F1.Swar.hor (l.map UInt8.toNat).reverse := by
  rw [PsLinesPredict.bswap_wob_toNat _ (by simp [hl]), List.map_map]
  simp [Function.comp_def]

theorem eq_of_bswap_wob {l1 l2 : List (BitVec 8)} (h1 : l1.length = 8) (h2 : l2.length = 8)
    (h : X86WP.bswap64 (wordOfBytes .W64 l1) = X86WP.bswap64 (wordOfBytes .W64 l2)) : l1 = l2 := by
  have h' := congrArg BitVec.toNat h
  rw [PsLinesPredict.bswap_wob_toNat _ h1, PsLinesPredict.bswap_wob_toNat _ h2] at h'
  have h3 := PsLinesPredict.hor_inj _ _ (by simp [h1, h2])
    (fun a ha => ConLecheX86.Prove.F1.Swar.map_toNat_lt a (List.mem_reverse.1 ha))
    (fun a ha => ConLecheX86.Prove.F1.Swar.map_toNat_lt a (List.mem_reverse.1 ha)) h'
  exact (List.map_inj_right (fun x y hxy => BitVec.eq_of_toNat_eq hxy)).1 (List.reverse_inj.1 h3)

/-- `hor` of a list is `0` only when every element is `0`. -/
theorem hor_eq_zero : ∀ (l : List Nat), ConLecheX86.Prove.F1.Swar.hor l = 0 → ∀ a ∈ l, a = 0
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    simp only [ConLecheX86.Prove.F1.Swar.hor] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · exact hor_eq_zero l (by omega) a ha

/-- The bit vectors of the bytes `bytesU L` are `L`. -/
theorem map_toBitVec_bytesU (L : List (BitVec 8)) : (bytesU L).map UInt8.toBitVec = L := by
  simp [bytesU, List.map_map, Function.comp_def]

/-- `bytesU` of the bit vectors of bytes `l` is `l`. -/
theorem bytesU_map_toBitVec (l : List UInt8) : bytesU (l.map UInt8.toBitVec) = l := by
  simp [bytesU, List.map_map, Function.comp_def]

/-- `win8 pre n v` has eight bytes when `pre` has `8 - n`. -/
theorem win8_length {pre : List UInt8} {n v : Nat} (hpre : pre.length = 8 - n) : (win8 pre n v).length = 8 := by
  simp only [win8, List.length_drop, List.length_append, PsLinesPredict.digitsN_length, hpre]
  omega

/-- `win8 pre (m + 1) v`: its first seven bytes, then the last digit of `v`. -/
theorem win8_snoc {pre : List UInt8} {m v : Nat} :
    win8 pre (m + 1) v = (pre ++ digitsN m (v / 10)).drop (pre.length + (m + 1) - 8) ++
      [UInt8.ofNat (0x30 + v % 10)] := by
  unfold win8
  rw [PsLinesPredict.digitsN_snoc, ← List.append_assoc,
    List.drop_append_of_le_length (by simp [PsLinesPredict.digitsN_length]; omega)]

theorem img_win8_toNat {pre : List UInt8} {m v : Nat} (hpre : pre.length = 8 - (m + 1)) :
    (X86WP.bswap64 (wordOfBytes .W64 ((win8 pre (m + 1) v).map UInt8.toBitVec))).toNat =
      (0x30 + v % 10) + 256 * ConLecheX86.Prove.F1.Swar.hor
        (((pre ++ digitsN m (v / 10)).drop (pre.length + (m + 1) - 8)).map UInt8.toNat).reverse := by
  rw [img_toNat _ (win8_length hpre), win8_snoc, List.map_append, List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, ConLecheX86.Prove.F1.Swar.hor, UInt8.toNat_ofNat']
  have : v % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : 0x30 + v % 10 < 2 ^ 8)]

theorem img_win8_low {pre : List UInt8} {n v : Nat} (hn : 1 ≤ n) (hpre : pre.length = 8 - n) :
    (BitVec.setWidth 8 (X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec)))).toNat =
      0x30 + v % 10 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [BitVec.toNat_setWidth, img_win8_toNat hpre]
  omega

/-- A low byte other than `9` of the load of `win8 pre n v`: the last digit of `v` is not `9`. -/
theorem last_ne_nine {pre : List UInt8} {n v : Nat} (hn : 1 ≤ n) (hpre : pre.length = 8 - n)
    (h9 : BitVec.setWidth 8 (X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec))) ≠ 57#8) :
    v % 10 ≠ 9 := by
  intro h
  apply h9
  apply BitVec.eq_of_toNat_eq
  rw [img_win8_low hn hpre]
  simp
  omega

/-- After a last digit other than `9`, the load of `win8 pre n (v + 1)` is the load of `win8 pre n v`, one up. -/
theorem img_win8_succ {pre : List UInt8} {n v : Nat} (hn : 1 ≤ n) (hpre : pre.length = 8 - n)
    (h9 : v % 10 ≠ 9) :
    X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec)) + 1#64 =
      X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n (v + 1)).map UInt8.toBitVec)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hq : (v + 1) / 10 = v / 10 := by omega
  have hr : (v + 1) % 10 = v % 10 + 1 := by omega
  apply BitVec.eq_of_toNat_eq
  have e1 := img_win8_toNat (v := v) hpre
  have e2 := img_win8_toNat (v := v + 1) hpre
  rw [hq, hr] at e2
  have hlt := (X86WP.bswap64 (wordOfBytes .W64 ((win8 pre (m + 1) (v + 1)).map UInt8.toBitVec))).isLt
  rw [e2] at hlt
  rw [BitVec.toNat_add, e1, e2, BitVec.toNat_ofNat]
  omega

/-- After a last digit other than `9`, `v + 1` has the first digit of `v` (`n ≥ 2` digits). -/
theorem digitsN_headD_succ {n v : Nat} (hn : 2 ≤ n) (h9 : v % 10 ≠ 9) :
    (digitsN n (v + 1)).headD 0 = (digitsN n v).headD 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  rw [PsLinesPredict.digitsN_succ (k + 1) (v + 1), PsLinesPredict.digitsN_succ (k + 1) v, List.headD_cons,
    List.headD_cons]
  have hq : (v + 1) / 10 = v / 10 := by omega
  have e : ∀ x, x / 10 ^ (k + 1) = x / 10 / 10 ^ k := fun x => by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
  rw [e, e v, hq]

/-- A number con-leche reads at the field `L` (`n` bytes, no LF among them, a value of at least `1`): its bytes are
the `n` digits of `v`, and `v` has `n` digits. -/
theorem parse_digitsN {L : List (BitVec 8)} {n v : Nat}
    (hp : ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n)) (hn : n ≤ L.length)
    (hno : 0x0A#8 ∉ L.take n) (h1 : 1 ≤ v) :
    bytesU (L.take n) = digitsN n v ∧ 10 ^ (n - 1) ≤ v ∧ v < 10 ^ n ∧ 1 ≤ n := by
  obtain ⟨s, hs, hst, _⟩ := ConLeche.Json.parseNumber_sound hp
  have hsplit := ConLecheX86.Prove.F1.line_drop hn (PsLinesPredict.ne_lf_of_not_mem_take hn hno)
  have hnl : n ≤ (line L).length := by
    rw [hsplit, List.length_append, ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hsl : s.length = n := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_drop] at this
    omega
  have htake : s = bytesU (L.take n) := by
    have e1 : (line L).take n = s := by rw [hs, List.take_left' hsl]
    have e2 : (line L).take n = bytesU (L.take n) := by
      rw [hsplit, List.take_left' (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega)]
    rw [← e1, e2]
  generalize hz : (v : Int) = z at hst
  cases hst with
  | neg hi => omega
  | @nonneg _ m hi =>
    have hm : m = v := by omega
    subst hm
    cases hi with
    | zero => omega
    | @digits d ds hd1 hd2 hds =>
      have hall : ∀ c ∈ d :: ds, ConLeche.Json.IsDigit c := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨by u8omega, hd2⟩
        · exact hds c hc
      have hlt := PsLinesPredict.digitsValue_lt (d :: ds) hall
      have hge := PsLinesPredict.digitsValue_ge (ds := ds) hd1
      have hdn := PsLinesPredict.digitsN_digitsValue _ (d :: ds) rfl hall
      rw [hsl] at hlt hdn
      have hn1 : n - 1 = ds.length := by simp at hsl; omega
      refine ⟨?_, ?_, hlt, by simp at hsl; omega⟩
      · rw [← htake, hdn]
      · rw [hn1]; exact hge

/-- A value of `n` digits with `100 ≤ v < 10^9` has `n` from 3 to 9. -/
theorem digits_len {n v : Nat} (hv1 : 10 ^ (n - 1) ≤ v) (hv2 : v < 10 ^ n) (h1 : 100 ≤ v) (h2 : v < 10 ^ 9) :
    3 ≤ n ∧ n ≤ 9 := by
  constructor
  · apply Nat.not_lt.1
    intro hlt
    have : 10 ^ n ≤ 10 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (10 : Nat) ^ 2 = 100 := rfl
    omega
  · apply Nat.not_lt.1
    intro hlt
    have : 10 ^ 9 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-! ## The facts the sites use (statements) -/

/-- The cells are a 24-byte region. -/
theorem p2Cells_memRegion (r : BitVec 64) : P2Cells r ⊢ memRegion r 24 := by
  have s1 : memRegion r 24 = memRegion r 8 ∗ memRegion (r + 8#64) 16 := memRegion_split r 8 16 (by decide)
  have s2 : memRegion (r + 8#64) 16 = memRegion (r + 8#64) 4 ∗ memRegion (r + 8#64 + 4#64) 12 :=
    memRegion_split _ 4 12 (by decide)
  have s3 : memRegion (r + 12#64) 12 = memRegion (r + 12#64) 1 ∗ memRegion (r + 12#64 + 1#64) 11 :=
    memRegion_split _ 1 11 (by decide)
  have s4 : memRegion (r + 13#64) 11 = memRegion (r + 13#64) 3 ∗ memRegion (r + 13#64 + 3#64) 8 :=
    memRegion_split _ 3 8 (by decide)
  have a2 : r + 8#64 + 4#64 = r + 12#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : r + 12#64 + 1#64 = r + 13#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : r + 13#64 + 3#64 = r + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2] at s2
  rw [a3] at s3
  rw [a4] at s4
  rw [s1, s2, s3, s4]
  unfold P2Cells
  refine sepExists_elim fun img => sepExists_elim fun val => sepExists_elim fun fb =>
    sepExists_elim fun off => ?_
  refine pure_elim fun _ => ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono ?_ (sepConj_mono ?_
    (sepConj_mono (entails_refl _) (pointsTo64_memRegion _ _))))
  · rw [pointsTo32_eq_pointsToBytes]; exact pointsToBytes_memRegion _ _
  · rw [← pointsToBytes_singleton]; exact pointsToBytes_memRegion _ _

/-- The state the entry stores (`0`, `-1` and `0` at `rsp`, `rsp + 8`, `rsp + 16`) is no prediction. -/
theorem pred2_entry : Pred2 0#64 0xFFFFFFFF#32 0xFF#8 0#64 := by
  exact Or.inl ⟨rfl, rfl, by decide⟩

/-- The entry's three stores over the 24-byte region give the cells. -/
theorem p2Cells_entry (r : BitVec 64) :
    (r ↦₆₄ 0#64) ∗ ((r + 8#64) ↦₆₄ 0xFFFFFFFFFFFFFFFF#64) ∗ ((r + 16#64) ↦₆₄ 0#64) ⊢ P2Cells r := by
  have hsplit : ((r + 8#64) ↦₆₄ 0xFFFFFFFFFFFFFFFF#64) ⊢
      ((r + 8#64) ↦₃₂ 0xFFFFFFFF#32) ∗ ((r + 12#64) ↦₈ 0xFF#8) ∗ memRegion (r + 13#64) 3 := by
    have e : unpack64 0xFFFFFFFFFFFFFFFF#64 =
        unpack32 0xFFFFFFFF#32 ++ ([0xFF#8] ++ [0xFF#8, 0xFF#8, 0xFF#8]) := by decide
    rw [pointsTo64_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, e, pointsToBytes_append,
      pointsToBytes_append]
    have a1 : r + 8#64 + BitVec.ofNat 64 (unpack32 0xFFFFFFFF#32).length = r + 12#64 := by
      rw [unpack32_length, BitVec.add_assoc]; rfl
    have a2 : r + 12#64 + BitVec.ofNat 64 [0xFF#8].length = r + 13#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [a1, a2, pointsToBytes_singleton]
    exact sepConj_mono_right (sepConj_mono_right (pointsToBytes_memRegion _ _))
  have step : (r ↦₆₄ 0#64) ∗ ((r + 8#64) ↦₆₄ 0xFFFFFFFFFFFFFFFF#64) ∗ ((r + 16#64) ↦₆₄ 0#64) ⊢
      ⌜Pred2 0#64 0xFFFFFFFF#32 0xFF#8 0#64⌝ ∗ (r ↦₆₄ 0#64) ∗ ((r + 8#64) ↦₃₂ 0xFFFFFFFF#32) ∗
        ((r + 12#64) ↦₈ 0xFF#8) ∗ memRegion (r + 13#64) 3 ∗ ((r + 16#64) ↦₆₄ 0#64) := by
    refine Entails.trans ?_ (pure_intro pred2_entry)
    refine Entails.trans (sepConj_mono_right (sepConj_mono_left hsplit)) ?_
    rw [sepConj_assoc, sepConj_assoc]
    exact entails_refl _
  intro h hh
  exact ⟨0#64, 0xFFFFFFFF#32, 0xFF#8, 0#64, step h hh⟩

theorem none_no_hit {bs : List (BitVec 8)} (hb : bs.length = 8) {fb : BitVec 8} (hfb : fb ≠ 0#8)
    (h0 : X86WP.bswap64 (wordOfBytes .W64 bs) = 0#64) (h1 : bs[0]'(by omega) = fb) : False := by
  have h' := congrArg BitVec.toNat h0
  rw [PsLinesPredict.bswap_wob_toNat _ hb] at h'
  have hz := hor_eq_zero _ (by simpa using h') (bs[0]'(by omega)).toNat
    (List.mem_reverse.2 (List.mem_map_of_mem (List.getElem_mem _)))
  apply hfb
  rw [← h1]
  exact BitVec.eq_of_toNat_eq (by simpa using hz)

/-- A hit: the load at the field `o` plus `n - 8` is `img` and the byte at `o` is `fb`; then the `n`
bytes at `o` are the digits of `v`. -/
theorem hit_bytes {L : List (BitVec 8)} {o v n : Nat} {pre : List UInt8} (hn1 : 3 ≤ n) (hn2 : n ≤ 9)
    (hn8 : n ≠ 8) (hpre : pre.length = 8 - n) (ho : 8 ≤ o + n) (hL : o + 9 ≤ L.length)
    (heq : X86WP.bswap64 (wordOfBytes .W64 ((L.drop (o + n - 8)).take 8)) =
      X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec)))
    (hfb : L[o]'(by omega) = ((digitsN n v).headD 0).toBitVec) :
    bytesU ((L.drop o).take n) = digitsN n v := by
  have hX : (L.drop (o + n - 8)).take 8 = (win8 pre n v).map UInt8.toBitVec :=
    eq_of_bswap_wob (by simp; omega) (by rw [List.length_map, win8_length hpre]) heq
  rcases (by omega : n ≤ 7 ∨ n = 9) with h7 | rfl
  · have hw : win8 pre n v = pre ++ digitsN n v := by
      unfold win8; rw [show pre.length + n - 8 = 0 by omega, List.drop_zero]
    rw [hw, List.map_append] at hX
    have hd := congrArg (List.drop (8 - n)) hX
    rw [List.drop_left' (by simp [hpre])] at hd
    rw [List.drop_take, List.drop_drop, show o + n - 8 + (8 - n) = o by omega,
      show 8 - (8 - n) = n by omega] at hd
    rw [hd]
    exact bytesU_map_toBitVec _
  · have hp0 : pre = [] := List.length_eq_zero_iff.1 (by omega)
    subst hp0
    have hw : win8 [] 9 v = (digitsN 9 v).drop 1 := rfl
    rw [hw, show o + 9 - 8 = o + 1 by omega] at hX
    obtain ⟨d, ds, hdd⟩ : ∃ d ds, digitsN 9 v = d :: ds := ⟨_, _, PsLinesPredict.digitsN_succ 8 v⟩
    rw [hdd] at hX hfb
    rw [List.drop_eq_getElem_cons (by omega : o < L.length), List.take_succ_cons, hX, hfb, hdd]
    simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
    simp only [bytesU, List.map_cons, List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec, List.map_id']

/-- After a hit on `v` whose last digit is not `9`: `img + 1`, `val + 1`, the same `fb` and `off`. -/
theorem Pred2V.next {img : BitVec 64} {val : BitVec 32} {fb : BitVec 8} {off : BitVec 64}
    (h : Pred2V img val fb off) (h9 : BitVec.setWidth 8 img ≠ 57#8) :
    Pred2V (img + 1#64) (val + 1#32) fb off := by
  obtain ⟨v, n, pre, hn1, hn2, hn8, hv1, hv2, hpre, rfl, rfl, rfl, rfl⟩ := h
  have h9' : v % 10 ≠ 9 := last_ne_nine (by omega) hpre h9
  refine ⟨v + 1, n, pre, hn1, hn2, hn8, by omega, ?_, hpre, ?_, rfl, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ 10 m
    omega
  · exact BitVec.ofNat_add_ofNat v 1
  · rw [digitsN_headD_succ (by omega) h9']
  · exact img_win8_succ (by omega) hpre h9'

/-- After a hit on `v` whose last digit is `9`: no prediction (`img = 0`, `off = 0`), `val + 1`, the same `fb`. -/
theorem Pred2V.reset {img : BitVec 64} {val : BitVec 32} {fb : BitVec 8} {off : BitVec 64}
    (h : Pred2V img val fb off) : Pred2 0#64 (val + 1#32) fb 0#64 := by
  obtain ⟨v, n, pre, hn1, _, _, _, _, _, _, _, rfl, _⟩ := h
  refine Or.inl ⟨rfl, rfl, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [PsLinesPredict.digitsN_succ, List.headD_cons]
  intro he
  have := congrArg BitVec.toNat he
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat'] at this
  simp at this
  omega

theorem Pred2V.set {L : List (BitVec 8)} {o n v : Nat} (hp : ConLeche.Json.parseNumber (line (L.drop o)) =
      some ((v : Int), (line (L.drop o)).drop n)) (hn : n ≤ (L.drop o).length)
    (hno : 0x0A#8 ∉ (L.drop o).take n) (h1 : 100 ≤ v) (h2 : v < 10 ^ 9) (h8 : ¬ (10 ^ 7 ≤ v ∧ v < 10 ^ 8))
    (ho : 8 ≤ o + n) (hL : o + 9 ≤ L.length)
    (h9 : BitVec.setWidth 8 (X86WP.bswap64 (wordOfBytes .W64 ((L.drop (o + n - 8)).take 8))) ≠ 57#8) :
    Pred2V (X86WP.bswap64 (wordOfBytes .W64 ((L.drop (o + n - 8)).take 8)) + 1#64) (BitVec.ofNat 32 (v + 1))
      (L[o]'(by omega)) (BitVec.ofNat 64 n - 8#64) := by
  obtain ⟨hb, hv1, hv2, hn1⟩ := parse_digitsN hp hn hno (by omega)
  have hn39 := digits_len hv1 hv2 h1 h2
  have hn8 : n ≠ 8 := by rintro rfl; exact h8 ⟨hv1, hv2⟩
  have hT : (L.drop o).take n = (digitsN n v).map UInt8.toBitVec := by rw [← hb, map_toBitVec_bytesU]
  have hfb : L[o]'(by omega) = ((digitsN n v).headD 0).toBitVec := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.drop_eq_getElem_cons (by omega : o < L.length), List.take_succ_cons,
      PsLinesPredict.digitsN_succ, List.map_cons] at hT
    rw [PsLinesPredict.digitsN_succ, List.headD_cons]
    exact (List.cons.inj hT).1
  obtain ⟨pre, hpre, hW⟩ : ∃ pre : List UInt8, pre.length = 8 - n ∧
      (L.drop (o + n - 8)).take 8 = (win8 pre n v).map UInt8.toBitVec := by
    rcases (by omega : n ≤ 7 ∨ n = 9) with h7 | rfl
    · refine ⟨bytesU ((L.drop (o + n - 8)).take (8 - n)), by simp [bytesU]; omega, ?_⟩
      have hw : win8 (bytesU ((L.drop (o + n - 8)).take (8 - n))) n v =
          bytesU ((L.drop (o + n - 8)).take (8 - n)) ++ digitsN n v := by
        unfold win8
        rw [show (bytesU ((L.drop (o + n - 8)).take (8 - n))).length + n - 8 = 0 by simp [bytesU]; omega,
          List.drop_zero]
      have ht := List.take_add (l := L.drop (o + n - 8)) (i := 8 - n) (j := n)
      rw [show 8 - n + n = 8 by omega, List.drop_drop, show o + n - 8 + (8 - n) = o by omega] at ht
      rw [hw, List.map_append, map_toBitVec_bytesU, ← hT, ht]
    · refine ⟨[], rfl, ?_⟩
      have hw : win8 [] 9 v = (digitsN 9 v).drop 1 := rfl
      have hd := congrArg (List.drop 1) hT
      rw [List.drop_take, List.drop_drop, ← List.map_drop] at hd
      rw [hw, show o + 9 - 8 = o + 1 by omega]
      exact hd
  have h9' : v % 10 ≠ 9 := by
    rw [hW] at h9
    exact last_ne_nine (by omega) hpre h9
  refine ⟨v + 1, n, pre, hn39.1, hn39.2, hn8, by omega, ?_, hpre, rfl, rfl, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ 10 m
    omega
  · rw [hfb, digitsN_headD_succ (by omega) h9']
  · rw [hW]
    exact img_win8_succ (by omega) hpre h9'

/-- The number `pf_nat` read (`100 ≤ v < 10^9`) has `n` from 3 to 9 bytes, the end of the line not among them. -/
theorem set_len {L : List (BitVec 8)} {n v : Nat} (hp : ConLeche.Json.parseNumber (line L) =
      some ((v : Int), (line L).drop n)) (hn : n ≤ L.length) (hno : 0x0A#8 ∉ L.take n) (h1 : 100 ≤ v)
    (h2 : v < 10 ^ 9) : 3 ≤ n ∧ n ≤ 9 := by
  obtain ⟨_, hv1, hv2, _⟩ := parse_digitsN hp hn hno (by omega)
  exact digits_len hv1 hv2 h1 h2

end ConLecheX86.Hand.Prove.F1.PsLinesPred2
