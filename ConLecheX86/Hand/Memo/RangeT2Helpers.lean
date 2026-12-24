import ConLecheX86.Hand.Memo.RangeCuts
import ConLecheX86.F2.Flush.Rehash.Rd64

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T2
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

/-! ## The entries' 8-byte loads -/

/-- **An 8-byte load over two cells of a list of 32-bit cells**: at the byte offset `off` (a multiple of 4), the
cell `off / 4` in the low half and the cell `off / 4 + 1` in the high half. -/
@[xside] theorem MemRd.of_words32_in_w64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a vs ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (vs.getD (off / 4 + 1) 0#32 ++ vs.getD (off / 4) 0#32) := by
  rw [WordList.addr_idx4 hk hal]
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair a vs _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64 h

/-- Two cells read as one word: the high cell times `2^32` plus the low cell. -/
theorem pair_toNat (hi lo : BitVec 32) : (hi ++ lo).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  rw [ConLecheX86.Prove.Env.Halves.append_toNat]; omega

/-! ## The second table's key word by word -/

/-- Word `n` (`1 ≤ n ≤ 6`) of the second table's key of the entries `vs` (`k = |vs|`): the entries `k + 1 - 2 n`
(high half) and `k - 2 n` (low half) when `2 n ≤ k`, the entry 0 alone when `2 n = k + 1`, else 0. -/
def kword (vs : List Nat) (n : Nat) : Nat :=
  if 2 * n ≤ vs.length then vs.getD (vs.length + 1 - 2 * n) 0 * 2 ^ 32 + vs.getD (vs.length - 2 * n) 0
  else if 2 * n = vs.length + 1 then vs.getD 0 0 else 0

/-- Word `m` of the entries read two by two. -/
theorem packW_getD : ∀ (l : List Nat) (m : Nat), (packW l).getD m 0 =
    if 2 * m + 2 ≤ l.length then l.getD (2 * m) 0 * 2 ^ 32 + l.getD (2 * m + 1) 0
    else if 2 * m + 1 = l.length then l.getD (2 * m) 0 else 0
  | [], m => by
    rw [packW.eq_1, List.getD_nil, List.length_nil]
    (repeat' split) <;> omega
  | [a], 0 => by
    simp only [packW.eq_2, List.length_singleton, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    simp
  | [a], m + 1 => by
    simp only [packW.eq_2, List.getD_cons_succ, List.getD_nil, List.length_singleton]
    (repeat' split) <;> omega
  | a :: b :: r, 0 => by
    simp only [packW.eq_3, List.length_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    rw [if_pos (by omega)]
    simp
  | a :: b :: r, m + 1 => by
    simp only [packW.eq_3, List.getD_cons_succ, List.length_cons]
    rw [packW_getD r m]
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    by_cases h1 : 2 * m + 2 ≤ r.length
    · rw [if_pos h1, if_pos (show 2 * m + 1 + 1 + 2 ≤ r.length + 1 + 1 by omega)]
    · rw [if_neg h1, if_neg (show ¬ 2 * m + 1 + 1 + 2 ≤ r.length + 1 + 1 by omega)]
      by_cases h2 : 2 * m + 1 = r.length
      · rw [if_pos h2, if_pos (show 2 * m + 1 + 1 + 1 = r.length + 1 + 1 by omega)]
      · rw [if_neg h2, if_neg (show ¬ 2 * m + 1 + 1 + 1 = r.length + 1 + 1 by omega)]

theorem getD_reverse (vs : List Nat) {j : Nat} (hj : j < vs.length) :
    vs.reverse.getD j 0 = vs.getD (vs.length - 1 - j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hj]

theorem imKey2_getD0 (e d : Nat) (vs : List Nat) :
    (imKey2 e d vs).getD 0 0 = (vs.length + 8 * d) * 2 ^ 32 + e := by
  simp only [imKey2, List.getD_cons_zero]

/-- **Word `m + 1` of the second table's key** is `kword`. -/
theorem imKey2_getD {e d : Nat} {vs : List Nat} (m : Nat) (hm : m < 6) (hk : vs.length ≤ 12) :
    (imKey2 e d vs).getD (m + 1) 0 = kword vs (m + 1) := by
  have hl := packW_length vs.reverse
  rw [List.length_reverse] at hl
  simp only [imKey2, List.getD_cons_succ]
  unfold kword
  by_cases hlt : m < (packW vs.reverse).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
      packW_getD, List.length_reverse]
    by_cases h1 : 2 * m + 2 ≤ vs.length
    · have h1' : 2 * (m + 1) ≤ vs.length := by omega
      rw [if_pos h1, if_pos h1', getD_reverse _ (by omega), getD_reverse _ (by omega),
        show vs.length - 1 - 2 * m = vs.length + 1 - 2 * (m + 1) by omega,
        show vs.length - 1 - (2 * m + 1) = vs.length - 2 * (m + 1) by omega]
    · have h1' : ¬ 2 * (m + 1) ≤ vs.length := by omega
      rw [if_neg h1, if_neg h1']
      by_cases h2 : 2 * m + 1 = vs.length
      · have h2' : 2 * (m + 1) = vs.length + 1 := by omega
        rw [if_pos h2, if_pos h2', getD_reverse _ (by omega), show vs.length - 1 - 2 * m = 0 by omega]
      · have h2' : ¬ 2 * (m + 1) = vs.length + 1 := by omega
        rw [if_neg h2, if_neg h2']
  · have h1' : ¬ 2 * (m + 1) ≤ vs.length := by omega
    have h2' : ¬ 2 * (m + 1) = vs.length + 1 := by omega
    rw [if_neg h1', if_neg h2', List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_replicate]
    split <;> rfl

theorem imKey2_length (e d : Nat) {vs : List Nat} (hk : vs.length ≤ 12) : (imKey2 e d vs).length = 7 := by
  have hl := packW_length vs.reverse
  rw [List.length_reverse] at hl
  simp only [imKey2, List.length_cons, List.length_append, List.length_replicate]
  omega

theorem list_eq_of_getD {L L' : List Nat} (hl : L.length = L'.length)
    (h : ∀ n, n < L.length → L.getD n 0 = L'.getD n 0) : L = L' := by
  apply List.ext_getElem hl
  intro n h1 h2
  have := h n h1
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

/-- **The second table's key, its seven words.** -/
theorem imKey2_eq (e d : Nat) {vs : List Nat} (hk : vs.length ≤ 12) :
    imKey2 e d vs = [(vs.length + 8 * d) * 2 ^ 32 + e, kword vs 1, kword vs 2, kword vs 3, kword vs 4,
      kword vs 5, kword vs 6] := by
  apply list_eq_of_getD (by rw [imKey2_length e d hk]; rfl)
  intro n hn
  rw [imKey2_length e d hk] at hn
  rcases n with _ | m
  · rw [imKey2_getD0, List.getD_cons_zero]
  · rw [imKey2_getD m (by omega) hk]
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A list of seven words is its seven words. -/
theorem list7_eq {L : List Nat} (h : L.length = 7) :
    L = [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0, L.getD 5 0, L.getD 6 0] := by
  apply list_eq_of_getD (by rw [h]; rfl)
  intro n hn
  rw [h] at hn
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kword_lt {vs : List Nat} (hv : ∀ i, vs.getD i 0 < 2 ^ 32) (n : Nat) : kword vs n < 2 ^ 64 := by
  unfold kword
  have h1 := hv (vs.length + 1 - 2 * n)
  have h2 := hv (vs.length - 2 * n)
  have h3 := hv 0
  (repeat' split) <;> omega

theorem getD_lt_of_mem {vs : List Nat} (hv : ∀ v ∈ vs, v < 2 ^ 32) (i : Nat) : vs.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : vs[i]? with
  | none => simp
  | some v => exact hv v (List.mem_of_getElem? h)

/-- Every word of the second table's key fits in 64 bits. -/
theorem imKey2_lt {e d : Nat} {vs : List Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hv : ∀ v ∈ vs, v < 2 ^ 32)
    (hk : vs.length ≤ 12) (q : Nat) : (imKey2 e d vs).getD q 0 < 2 ^ 64 := by
  have hs : satLbr = 65535 := rfl
  rw [imKey2_eq e d hk]
  have hw := kword_lt (getD_lt_of_mem hv)
  have h0 : (vs.length + 8 * d) * 2 ^ 32 + e < 2 ^ 64 := by
    have : vs.length + 8 * d < 2 ^ 32 := by omega
    omega
  rcases q with _ | _ | _ | _ | _ | _ | _ | q <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
    first | exact h0 | exact hw _ | exact Nat.two_pow_pos 64

/-! ## The call's key words as 64-bit words -/

section
variable {V : Tables2}

theorem vsN_length (x : Args V) : (vsN x).length = x.vs.length := List.length_map _

theorem vsN_getD (x : Args V) (i : Nat) : (vsN x).getD i 0 = (x.vs.getD i 0#32).toNat := by
  unfold vsN
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.vs[i]? <;> rfl

theorem vsN_lt (x : Args V) : ∀ v ∈ vsN x, v < 2 ^ 32 := by
  intro v hv
  unfold vsN at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
  exact w.isLt

/-- The call's key words fit in 64 bits. -/
theorem kw2_lt (x : Args V) (t : MachineData) (he : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hd : t.regs.rcx.toBitVec.toNat < satLbr) (hk : x.vs.length ≤ 12) (q : Nat) : (kw2 x t).getD q 0 < 2 ^ 64 :=
  imKey2_lt he hd (vsN_lt x) (by rw [vsN_length]; exact hk) q

/-- **Word 0 of the call's key**: `(k + 8 d) · 2^32 + e`. -/
theorem kv_w0 (x : Args V) (t : MachineData) :
    kv (kw2 x t) 0 = BitVec.ofNat 64 ((x.vs.length + 8 * t.regs.rcx.toBitVec.toNat) * 2 ^ 32 +
      t.regs.rdi.toBitVec.toNat) := by
  unfold kv kw2
  rw [imKey2_getD0, vsN_length]

/-- The key register `((k + d · 8) << 32) | e` is word 0 of the key. -/
theorem w0_eq {rk rd re : BitVec 64} (hk : rk.toNat + 8 * rd.toNat < 2 ^ 32) (he : re.toNat < 2 ^ 32) :
    (rk + rd * 8#64) <<< 32 ||| re = BitVec.ofNat 64 ((rk.toNat + 8 * rd.toNat) * 2 ^ 32 + re.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : (rk.toNat + rd.toNat * (8 % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = rk.toNat + 8 * rd.toNat := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega : (rk.toNat + 8 * rd.toNat) * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (rk.toNat + 8 * rd.toNat) * 2 ^ 32 + re.toNat < 2 ^ 64),
    Nat.mul_comm (rk.toNat + 8 * rd.toNat) (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt he]

/-- **Word `n` of the call's key, two entry cells** (`2 n ≤ k`): the cells `k + 1 - 2 n` (high) and `k - 2 n`
(low), as one 8-byte load at `top - 8 n` reads them. -/
theorem kv_pair (x : Args V) (t : MachineData) {n : Nat} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) (hk : x.vs.length ≤ 12)
    (h : 2 * n ≤ x.vs.length) :
    kv (kw2 x t) n = x.vs.getD (x.vs.length + 1 - 2 * n) 0#32 ++ x.vs.getD (x.vs.length - 2 * n) 0#32 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold kv kw2
  rw [imKey2_getD m (by omega) (by rw [vsN_length]; exact hk)]
  unfold kword
  rw [vsN_length, if_pos h, vsN_getD, vsN_getD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, pair_toNat]
  have := (x.vs.getD (x.vs.length + 1 - 2 * (m + 1)) 0#32).isLt
  have := (x.vs.getD (x.vs.length - 2 * (m + 1)) 0#32).isLt
  apply Nat.mod_eq_of_lt
  omega

/-- **Word `n` of the call's key, the first entry alone** (`2 n = k + 1`), as a 4-byte load at `top - 4 k` leaves
it in a register. -/
theorem kv_one (x : Args V) (t : MachineData) {n : Nat} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) (hk : x.vs.length ≤ 12)
    (h : 2 * n = x.vs.length + 1) : kv (kw2 x t) n = BitVec.setWidth 64 (x.vs.getD 0 0#32) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold kv kw2
  rw [imKey2_getD m (by omega) (by rw [vsN_length]; exact hk)]
  unfold kword
  rw [vsN_length, if_neg (by omega), if_pos h, vsN_getD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

/-- **Word `n` of the call's key past the entries** (`k + 1 < 2 n`): 0. -/
theorem kv_zero (x : Args V) (t : MachineData) {n : Nat} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) (hk : x.vs.length ≤ 12)
    (h : x.vs.length + 1 < 2 * n) : kv (kw2 x t) n = 0#64 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold kv kw2
  rw [imKey2_getD m (by omega) (by rw [vsN_length]; exact hk)]
  unfold kword
  rw [vsN_length, if_neg (by omega), if_neg (by omega)]

/-- The byte offset of the load at `top - c` from the entries' start `top - 4 k`, as the stepper writes it. -/
theorem off_eq {k c : Nat} (hc : c ≤ 4 * k) (hk : 4 * k < 2 ^ 64) :
    (BitVec.ofNat 64 (4 * k) - BitVec.ofNat 64 c).toNat = 4 * k - c := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- **The 8-byte load at `top - 8 n`** (`2 n ≤ k`) is word `n` of the call's key. -/
theorem u64_kv (x : Args V) (t : MachineData) {n c : Nat} (hc : c = 8 * n) (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (hk : x.vs.length ≤ 12) (h : 2 * n ≤ x.vs.length) :
    u64At x.vs ((BitVec.ofNat 64 (4 * x.vs.length) - BitVec.ofNat 64 c).toNat / 4) = kv (kw2 x t) n := by
  rw [off_eq (by omega) (by omega), kv_pair x t hn1 hn6 hk h]
  unfold u64At
  rw [show (4 * x.vs.length - c) / 4 + 1 = x.vs.length + 1 - 2 * n by omega,
    show (4 * x.vs.length - c) / 4 = x.vs.length - 2 * n by omega]
  rfl

/-- **The 4-byte load at `top - 4 k`** (the first entry; `2 n = k + 1`) is word `n` of the call's key. -/
theorem one_kv (x : Args V) (t : MachineData) {n c : Nat} (hc : c = 4 * x.vs.length) (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (hk : x.vs.length ≤ 12) (h : 2 * n = x.vs.length + 1) :
    BitVec.setWidth 64 (x.vs.getD ((BitVec.ofNat 64 (4 * x.vs.length) - BitVec.ofNat 64 c).toNat / 4) 0#32) =
      kv (kw2 x t) n := by
  rw [off_eq (by omega) (by omega), kv_one x t hn1 hn6 hk h, show (4 * x.vs.length - c) / 4 = 0 by omega]

end

/-! ## The slot -/

/-- The second table does not wrap. -/
theorem geom_end2 {m : TblImg} (hg : TblGeom m) : m.base2.toNat + 8 * m.ws2.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hb2, hl2, h, -, -⟩ := hg
  omega

theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The slot's key words** at the byte offset `o` (a multiple of 64): its words 0-3 and 5-7. -/
theorem slotKey2_eq (ws : List (BitVec 64)) {o : Nat} (ho : o % 64 = 0) :
    slotKey ws 8 [0, 1, 2, 3, 5, 6, 7] (o / 64) =
      [(ws.getD (o / 8) 0).toNat, (ws.getD (o / 8 + 1) 0).toNat, (ws.getD (o / 8 + 2) 0).toNat,
        (ws.getD (o / 8 + 3) 0).toNat, (ws.getD (o / 8 + 5) 0).toNat, (ws.getD (o / 8 + 6) 0).toNat,
        (ws.getD (o / 8 + 7) 0).toNat] := by
  have hw : 8 * (o / 64) = o / 8 := by omega
  simp only [slotKey, List.map_cons, List.map_nil, hw, Nat.add_zero]

/-- **A slot whose seven key words are the words `kv K q` of a key `K` of seven words** has the key words `K`. -/
theorem slotKey2_of {ws : List (BitVec 64)} {o : Nat} (ho : o % 64 = 0) {K : List Nat} (hK : K.length = 7)
    (hlt : ∀ q, K.getD q 0 < 2 ^ 64)
    (h0 : ws.getD (o / 8) 0 = kv K 0) (h1 : ws.getD (o / 8 + 1) 0 = kv K 1)
    (h2 : ws.getD (o / 8 + 2) 0 = kv K 2) (h3 : ws.getD (o / 8 + 3) 0 = kv K 3)
    (h5 : ws.getD (o / 8 + 5) 0 = kv K 4) (h6 : ws.getD (o / 8 + 6) 0 = kv K 5)
    (h7 : ws.getD (o / 8 + 7) 0 = kv K 6) :
    slotKey ws 8 [0, 1, 2, 3, 5, 6, 7] (o / 64) = K := by
  rw [slotKey2_eq ws ho, h0, h1, h2, h3, h5, h6, h7]
  simp only [kv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _)]
  exact (list7_eq hK).symm

/-- A word of a slot inside a writable table. -/
theorem slot_wr [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.sub _ _ (by omega)

/-- The first word of a slot inside a writable table. -/
theorem slot_wr0 [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (hc : Y.toNat + 8 ≤ n) :
    WrOK (b + Y) 8 := by
  have e : b + Y = b + BitVec.ofNat 64 Y.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]; exact h.sub _ _ (by omega)

/-! ## Branch facts -/

theorem ne_of_beq {r : BitVec 64} {n : Nat} (h : (r == BitVec.ofNat 64 n) = false) (hn : n < 2 ^ 64) :
    r.toNat ≠ n := by
  intro he
  have : r = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact he)
  rw [this, beq_self_eq_true] at h
  cases h

theorem toNat_of_eq {r : BitVec 64} {n : Nat} (h : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : r.toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (of_decide_eq_false (ult_eq h))

theorem ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat :=
  of_decide_eq_true (ult_eq h)

/-- **A slot word as the stepper reads it** at the byte offset `o + 8 p` of a word list (`o` a multiple of 8). -/
theorem rd_word (ws : List (BitVec 64)) {o c p : Nat} (ho : o % 8 = 0) (hc : c = 8 * p) :
    ws.getD ((o + c) / 8) 0#64 >>> (8 * ((o + c) % 8)) = ws.getD (o / 8 + p) 0 := by
  rw [show (o + c) % 8 = 0 by omega, show (o + c) / 8 = o / 8 + p by omega, Nat.mul_zero,
    BitVec.ushiftRight_zero]
  rfl

/-- The stepper's default word is the cut table's. -/
theorem getD0 (ws : List (BitVec 64)) (i : Nat) : ws.getD i 0#64 = ws.getD i 0 := rfl

/-- A state whose `r9` is `v` is the state with `r9 := v`. -/
theorem wpS_r9 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h9 : s.regs.r9.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨v⟩ } } M) : wpS p Q E s M := by
  subst h9
  exact hw

/-! ## The hit and the miss's table -/

/-- **A hit in the second table** (`hit2_stmt`). -/
theorem hit2 : hit2_stmt := by
  intro st m hm hwf e d vs he hd hv h5 h12 Y hY hk
  have hkey : keptMemo2.key ⟨e, d, vs⟩ = some (slotKey m.ws2 keptMemoW2 keptMemo2.kpos (Y.toNat / 64)) := by
    show inst2Key ⟨e, d, vs⟩ = some (slotKey m.ws2 8 [0, 1, 2, 3, 5, 6, 7] (Y.toNat / 64))
    rw [hk]; unfold inst2Key; exact if_pos ⟨he, hd, hv, h5, h12⟩
  have hh : instHolds st ⟨e, d, vs⟩ (slotRes m.ws2 keptMemoW2 keptMemo2.rpos (Y.toNat / 64)) :=
    (hm.inv2 hwf).hit hkey
  have hr : slotRes m.ws2 keptMemoW2 keptMemo2.rpos (Y.toNat / 64) = (m.ws2.getD (Y.toNat / 8 + 4) 0).toNat := by
    show (m.ws2.getD (8 * (Y.toNat / 64) + 4) 0).toNat = _
    rw [show 8 * (Y.toNat / 64) = Y.toNat / 8 by omega]
  rw [hr] at hh
  exact hh.2

theorem write2 {st st' : Store} {m : TblImg} (hm : TblOK st m) (hwf : st.WF) (hwf' : st'.WF)
    {e d : Nat} {vs : List Nat} {E : Expr} {As : Array Expr} {w : BitVec 64}
    (he : e < 2 ^ 32) (hd : d < satLbr) (hv : ∀ v ∈ vs, v < 2 ^ 32) (h5 : 5 ≤ vs.length) (h12 : vs.length ≤ 12)
    (hdec : st.decodeE e = some E) (ha : ArgsDec st vs.toArray As)
    (hrun : instRevRangeWF2 memoNever st e vs.toArray 0 vs.length d = some (w.toNat, st'))
    {Y : BitVec 64} (hY : SlotIn2 m Y) {ws : List (BitVec 64)} (hmiss : Miss2 m Y (imKey2 e d vs) 7 ws)
    (s : BitVec 64) :
    TblOK st' { m with slot := s, ws2 := ws.set (Y.toNat / 8 + 4) w } ∧
      TblSame m { m with slot := s, ws2 := ws.set (Y.toNat / 8 + 4) w } := by
  obtain ⟨hY64, hYl⟩ := hY
  obtain ⟨hlen, hoth, hk4, hk5, hk6, hk7⟩ := hmiss
  obtain ⟨g0, g1, g2, g3⟩ := hk4 (by omega)
  have g5 := hk5 (by omega)
  have g6 := hk6 (by omega)
  have g7 := hk7 (by omega)
  have hx : Ext st st' := range_ext hwf hdec ha hrun
  have hlen' : (ws.set (Y.toNat / 8 + 4) w).length = m.ws2.length := by rw [List.length_set, hlen]
  have hsame : TblSame m { m with slot := s, ws2 := ws.set (Y.toNat / 8 + 4) w } := TblSame.put m s rfl hlen'
  refine ⟨⟨hm.inv1.ext hwf hx, fun _ => ?_, hm.geom.of_same hsame, hm.long.ext hwf hx⟩, hsame⟩
  have hw0 : 8 * (Y.toNat / 64) = Y.toNat / 8 := by omega
  have hkey : keptMemo2.key ⟨e, d, vs⟩ = some (imKey2 e d vs) := by
    show inst2Key _ = _; unfold inst2Key; exact if_pos ⟨he, hd, hv, h5, h12⟩
  have hc : keptMemo2.Holds st' ⟨e, d, vs⟩ w.toNat :=
    show instHolds st' ⟨e, d, vs⟩ w.toNat from
      ⟨⟨E, As, decodeE_ext hx hdec, ha.ext hx⟩, range_rewalk hwf hdec ha hrun hwf' (Ext.refl _)⟩
  have hne : ∀ p, p ≠ 4 → (ws.set (Y.toNat / 8 + 4) w).getD (Y.toNat / 8 + p) 0 = ws.getD (Y.toNat / 8 + p) 0 := by
    intro p hp
    rw [InstMemo.getD_set_eq]
    split
    · omega
    · rfl
  have hk : slotKey (ws.set (Y.toNat / 8 + 4) w) keptMemoW2 keptMemo2.kpos (Y.toNat / 64) = imKey2 e d vs :=
    slotKey2_of hY64 (imKey2_length e d h12) (imKey2_lt he hd hv h12)
      (by rw [show Y.toNat / 8 = Y.toNat / 8 + 0 by omega, hne 0 (by omega)]; exact g0)
      (by rw [hne 1 (by omega)]; exact g1) (by rw [hne 2 (by omega)]; exact g2)
      (by rw [hne 3 (by omega)]; exact g3) (by rw [hne 5 (by omega)]; exact g5)
      (by rw [hne 6 (by omega)]; exact g6) (by rw [hne 7 (by omega)]; exact g7)
  have hr : slotRes (ws.set (Y.toNat / 8 + 4) w) keptMemoW2 keptMemo2.rpos (Y.toNat / 64) = w.toNat := by
    show ((ws.set (Y.toNat / 8 + 4) w).getD (8 * (Y.toNat / 64) + 4) 0).toNat = _
    rw [hw0, InstMemo.getD_set_eq, if_pos ⟨rfl, by omega⟩]
  refine TblInv.write (hm.inv2 hwf) hwf hwf' hx ?_ ?_ hkey hc hk hr ?_
  · intro p hp
    simp only [keptMemo2, inst2Kind, List.mem_cons, List.not_mem_nil, or_false] at hp
    show p < 8
    omega
  · show 4 < 8; omega
  · intro n hn
    simp only [keptMemoW2, inst2W] at hn
    rw [InstMemo.getD_set_eq, if_neg (by omega)]
    exact hoth n (by omega)

/-- **A miss's table keeps `inst_lr`'s entries**: the slot written has a key of `inst_rev_range_c`, every other slot is as it was. -/
theorem keep2 {m : TblImg} {e d : Nat} {vs : List Nat} {w : BitVec 64}
    (he : e < 2 ^ 32) (hd : d < satLbr) (hv : ∀ v ∈ vs, v < 2 ^ 32) (h5 : 5 ≤ vs.length) (h12 : vs.length ≤ 12)
    {Y : BitVec 64} (hY : SlotIn2 m Y) {ws : List (BitVec 64)} (hmiss : Miss2 m Y (imKey2 e d vs) 7 ws) :
    LrKeep m.ws2 (ws.set (Y.toNat / 8 + 4) w) := by
  obtain ⟨hY64, hYl⟩ := hY
  obtain ⟨hlen, hoth, hk4, -, -, -⟩ := hmiss
  have g0 := (hk4 (by omega)).1
  have hw0 : 8 * (Y.toNat / 64) = Y.toNat / 8 := by omega
  have hkey : inst2Key ⟨e, d, vs⟩ = some (imKey2 e d vs) := by unfold inst2Key; exact if_pos ⟨he, hd, hv, h5, h12⟩
  refine LrKeep.key2 (q := Y.toNat / 64) ?_ ?_
  · rw [hw0, InstMemo.getD_set_eq, if_neg (by omega), g0]
    refine lrBit_key2 hkey ?_
    unfold kv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (imKey2_lt he hd hv h12 0)]
    rfl
  · intro n hn
    rw [InstMemo.getD_set_eq, if_neg (by omega)]
    exact hoth n (by omega)

/-- The access facts of an image at the same place. -/
theorem acc_same [XHost] {m m' : TblImg} (hs : TblSame m m') {S : BitVec 64} (h : TblAcc S m) : TblAcc S m' := by
  obtain ⟨hb, -, -, -, hb2, hl, hl2⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [hb, hl]; exact h1, by rw [hb2, hl2]; exact h2, h3, h4, h5, by rw [hl]; exact h6⟩

/-- The cells of the call's image at the view `imT0 V G`. -/
theorem cells_vi [XHost] {V : Tables2} {G : TblImg} (S : BitVec 64) (x : Args (imT0 V G)) :
    (imT0 V G).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells0 S x.vi.2) := rfl

/-- **The hit's answer**: a slot of the second table whose seven key words are the call's holds the memo-free
answer of the call in its word 4, the store unchanged. -/
theorem hit_res [XHost] {V : Tables2} {G : TblImg} (x : Args (imT0 V G)) (t : MachineData) {Y : BitVec 64}
    (htok : TblOK x.st x.vi.2) (hwf : x.st.WF) (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hcx : t.regs.rcx.toBitVec.toNat < satLbr) (hk : TwoK x) (hY : SlotIn2 x.vi.2 Y)
    (hh : Hit2 x.vi.2 Y (kw2 x t) 6) (h7 : x.vi.2.ws2.getD (Y.toNat / 8 + 7) 0 = kv (kw2 x t) 6) :
    instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some ((x.vi.2.ws2.getD (Y.toNat / 8 + 4) 0).toNat, x.st) := by
  obtain ⟨g0, g1, g2, g3, g5, g6⟩ := hh
  have hkey := slotKey2_of hY.1 (imKey2_length _ _ (by rw [vsN_length]; exact hk.2)) (kw2_lt x t hrdi hcx hk.2)
    g0 g1 g2 g3 (g5 (by omega)) (g6 (by omega)) h7
  have := hit2 (e := t.regs.rdi.toBitVec.toNat) (d := t.regs.rcx.toBitVec.toNat) (vs := vsN x) htok hwf hrdi hcx
    (vsN_lt x) (by rw [vsN_length]; exact hk.1) (by rw [vsN_length]; exact hk.2) hY.1 hkey
  rw [vsN_length] at this
  exact this

end ConLecheX86.F2.Prove.Kept.RangeMF3.T2
