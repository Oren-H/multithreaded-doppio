import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Hand.Prove.Store.HotSeq

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left)

/-! ## A path over any homes -/

/-- The `n`-th slot of the path with the homes `home` in a ring of `N` slots. -/
def path (N : Nat) (home : Nat → Nat) (n : Nat) : Nat := (home (placeOf n) + (n - 8 * placeOf n)) % N

section Path

variable {N : Nat} {home : Nat → Nat}

theorem path_lt (hN : 0 < N) (n : Nat) : path N home n < N := Nat.mod_lt _ hN

/-- **One slot further**: but where a new home begins. -/
theorem path_on {n : Nat} (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) : path N home (n + 1) = (path N home n + 1) % N := by
  have e : placeOf (n + 1) = placeOf n := by unfold placeOf; omega
  have e2 : n + 1 - 8 * placeOf n = (n - 8 * placeOf n) + 1 := by unfold placeOf; omega
  unfold path
  rw [e, e2, Nat.mod_add_mod, Nat.add_assoc]

/-- **The next home**: after 8 slots, 65 times. -/
theorem path_far {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    path N home (n + 1) = home (placeOf (n + 1)) % N := by
  have e2 : n + 1 - 8 * placeOf (n + 1) = 0 := by unfold placeOf; omega
  unfold path
  rw [e2, Nat.add_zero]

/-- Behind the last home the path goes round the table. -/
theorem path_ring (d : Nat) : path N home (520 + d) = (home 65 + d) % N := by
  have e : placeOf (520 + d) = 65 := by unfold placeOf; omega
  have e2 : 520 + d - 8 * 65 = d := by omega
  unfold path
  rw [e, e2]

/-- **Every slot is met** within `520 + N` steps. -/
theorem path_meets {i : Nat} (hi : i < N) : ∃ d, d < 520 + N ∧ path N home d = i := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  refine ⟨520 + (i + N - home 65 % N) % N, ?_, ?_⟩
  · have := Nat.mod_lt (i + N - home 65 % N) hN
    omega
  rw [path_ring, Nat.add_mod_mod]
  have e : home 65 + (i + N - home 65 % N) = i + N * (home 65 / N + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod (home 65) N
    have := Nat.mod_lt (home 65) hN
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

end Path

/-! ## The homes of a node of T_GEN -/

/-- The multiplier of the fold, `imulq $-1640531535`. -/
def HCK : BitVec 64 := BitVec.ofInt 64 (-1640531535)

/-- One word into the fold: add, multiply, fold the high half down. -/
def foldW (x w : BitVec 64) : BitVec 64 := ((x + w) * HCK) ^^^ (((x + w) * HCK) >>> 32)

/-- The words of a key in the order of the fold. -/
def wayWords (v : Node) : List (BitVec 64) := if genVar v then genKeyWords v else [genW3 v, genW1 v]

/-- The home `i` from the words of a key alone: the fold from the number `i` on, times `HC`, its high `lg` bits. -/
def homeG (lg i : Nat) (ws : List (BitVec 64)) : Nat := (HC * ws.foldl foldW (BitVec.ofNat 64 i)).toNat / 2 ^ (64 - lg)

namespace GenImg

/-- The first home of a node, by its hash: in the first `2 ^ flg` places, `flg` at most the table's log. -/
def homeF (t : GenImg) (v : Node) : Nat := (genH64 v).toNat / 2 ^ (64 - min t.flg t.lg)

/-- The home `i` of a node: the first by its hash, the further ones by its words, in the whole table. -/
def homeW (t : GenImg) (v : Node) (i : Nat) : Nat := if i = 0 then t.homeF v else homeG t.lg i (wayWords v)

/-- No path is longer before it meets an empty slot (`GenOKx.exists_empty`). -/
def seqLen (t : GenImg) : Nat := 520 + t.n

/-- **The path of a node**. -/
def way (t : GenImg) (v : Node) : Nat → Nat := path t.n (t.homeW v)

theorem n_pos (t : GenImg) : 0 < t.n := Nat.two_pow_pos _

theorem way_lt (t : GenImg) (v : Node) (d : Nat) : t.way v d < t.n := path_lt t.n_pos d

theorem homeW_lt (t : GenImg) (v : Node) (i : Nat) (h2 : t.lg ≤ 64) : t.homeW v i < t.n := by
  have hw : ∀ (w : BitVec 64) (l : Nat), l ≤ t.lg → w.toNat / 2 ^ (64 - l) < t.n := by
    intro w l hl
    unfold n
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  unfold homeW
  split
  · exact hw _ _ (Nat.min_le_right _ _)
  · exact hw _ _ (Nat.le_refl _)

/-- The path begins at the first home. -/
theorem way_zero (t : GenImg) (v : Node) (h2 : t.lg ≤ 64) : t.way v 0 = t.homeF v := by
  show t.homeW v 0 % t.n = _
  rw [Nat.mod_eq_of_lt (t.homeW_lt v 0 h2)]
  rfl

theorem put_way (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).way = t.way := rfl

end GenImg

/-! ## The registers -/

/-- The fold of a node of fixed size, from its number on. -/
theorem fold_fix {v : Node} (hv : genVar v = false) (x : BitVec 64) :
    (wayWords v).foldl foldW x = foldW (foldW x (genW3 v)) (genW1 v) := by
  unfold wayWords
  rw [hv]
  rfl

/-- Where word 3 is not key: `st_gen_fix0` and the makers of its kinds leave the addition out. -/
theorem foldW_zero (x : BitVec 64) : foldW x 0#64 = (x * HCK) ^^^ ((x * HCK) >>> 32) := by
  unfold foldW
  rw [BitVec.add_zero]

theorem genW3_of_not_key {v : Node} (h : genKey3 v = false) : genW3 v = 0#64 := by
  cases v with
  | e e => cases e <;> first | rfl | (simp [genKey3] at h)
  | n n => cases n <;> first | rfl | (simp [genKey3] at h)
  | _ => rfl

/-- The fold of a chunk, one word more: the loop's step. -/
theorem fold_take_succ {l : List (BitVec 64)} {j : Nat} (hj : j < l.length) (x : BitVec 64) :
    (l.take (j + 1)).foldl foldW x = foldW ((l.take j).foldl foldW x) (l.getD j 0#64) := by
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- **The slot by bytes from the number**: `shrq S_TGEN_SHIFT; andq $-8`. -/
theorem home_bytes {l : Nat} (h2 : l ≤ 56) (w : BitVec 64) :
    ((w >>> (61 - l)) &&& 18446744073709551608#64).toNat = 8 * (w.toNat / 2 ^ (64 - l)) := by
  have hw := w.isLt
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e : 2 ^ (64 - l) = 2 ^ (61 - l) * 8 := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [e, ← Nat.div_div_eq_div_mul]
  have hlt : w.toNat / 2 ^ (61 - l) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw
  generalize w.toNat / 2 ^ (61 - l) = q at hlt ⊢
  have : (BitVec.ofNat 64 q &&& 18446744073709551608#64).toNat = 8 * (q / 8) := by
    have hh : BitVec.ofNat 64 q &&& 18446744073709551608#64 = (BitVec.ofNat 64 q >>> 3) <<< 3 := by
      generalize BitVec.ofNat 64 q = b
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
      by_cases h3 : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      · rw [show 3 + (i - 3) = i by omega]
        have hc : (18446744073709551608#64).getLsbD i = true := by
          have : ∀ j : Fin 64, 3 ≤ j.val → (18446744073709551608#64).getLsbD j.val = true := by decide
          exact this ⟨i, hi⟩ (by show 3 ≤ i; omega)
        simp [h3, hc]
    rw [hh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  exact this

/-- The first look: the hash of the node, `shrq` by the first range's shift; `andq $-8`. -/
theorem GenImg.first_step {t : GenImg} (h1 : t.flg ≤ t.lg) (h2 : t.lg ≤ 31) (v : Node) :
    ((genH64 v >>> (61 - t.flg)) &&& 18446744073709551608#64).toNat = 8 * t.way v 0 := by
  rw [home_bytes (by omega), t.way_zero v (by omega)]
  unfold GenImg.homeF
  rw [Nat.min_eq_left h1]

/-- **One slot further**, by bytes: `addq $8; andq S_TGEN_MASK`. -/
theorem GenImg.on_step {t : GenImg} (h2 : t.lg ≤ 31) {v : Node} {n : Nat} {r : BitVec 64} (hr : r.toNat = 8 * t.way v n)
    (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) :
    ((r + 8#64) &&& BitVec.ofNat 64 ((t.n - 1) * 8)).toNat = 8 * t.way v (n + 1) := by
  have hi := t.way_lt v n
  have hp : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) h2
  have e0 : t.way v (n + 1) = (t.way v n + 1) % t.n := path_on hn
  rw [e0]
  generalize t.way v n = i at hr hi ⊢
  have hn2 : t.n = 2 ^ t.lg := rfl
  have hpos := t.n_pos
  have e1 : r + 8#64 = BitVec.ofNat 64 ((i + 1) * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e1, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (i + 1) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (t.n - 1) * 8 < 2 ^ 64)]
  have e2 : (i + 1) * 8 = (i + 1) <<< 3 := by rw [Nat.shiftLeft_eq]
  have e3 : (t.n - 1) * 8 = (t.n - 1) <<< 3 := by rw [Nat.shiftLeft_eq]
  rw [e2, e3, ← Nat.shiftLeft_and_distrib, hn2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.mul_comm]

/-- **The next home**, by bytes, from the fold's end `w` times `HC`. -/
theorem GenImg.far_step {t : GenImg} (h1 : 3 ≤ t.lg) (h2 : t.lg ≤ 31) {v : Node} {n : Nat} {w : BitVec 64}
    (hw : w = (wayWords v).foldl foldW (BitVec.ofNat 64 (placeOf (n + 1)))) (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    (((HC * w) >>> (61 - t.lg)) &&& 18446744073709551608#64).toNat = 8 * t.way v (n + 1) := by
  have e0 : t.way v (n + 1) = t.homeW v (placeOf (n + 1)) % t.n := path_far h16 hn
  have hne : placeOf (n + 1) ≠ 0 := by unfold placeOf; omega
  rw [home_bytes (by omega), e0, Nat.mod_eq_of_lt (t.homeW_lt v _ (by omega))]
  unfold GenImg.homeW homeG
  rw [ite_eq_right hne, hw]

theorem placeOf_on {n : Nat} (hn : (n + 1) % 8 ≠ 0) : placeOf (n + 1) = placeOf n ∧ (n + 1) % 8 = n % 8 + 1 := by
  unfold placeOf; omega

theorem placeOf_far {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) : placeOf (n + 1) = placeOf n + 1 := by
  unfold placeOf; omega

theorem placeOf_stay {n : Nat} (hn : 528 ≤ n + 1) (h16 : (n + 1) % 8 = 0) : placeOf (n + 1) = 65 ∧ placeOf n = 65 := by
  unfold placeOf; omega

theorem placeOf_le (n : Nat) : placeOf n ≤ 65 := Nat.min_le_right _ _

/-- The count after `n` steps, above `u` units. -/
def up (u n : Nat) : BitVec 32 := BitVec.ofNat 32 (u + 16 * placeOf n + 2 ^ 29 * (n % 8))

theorem up_zero (u : Nat) : up u 0 = BitVec.ofNat 32 u := rfl

theorem up_toNat {u : Nat} (hu : u < 16) (n : Nat) : (up u n).toNat = u + 16 * placeOf n + 2 ^ 29 * (n % 8) := by
  unfold up
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold placeOf
  omega

/-- `addl $536870912`: the carry says that a home ends. -/
theorem up_carry {u : Nat} (hu : u < 16) (n : Nat) : 2 ^ 32 ≤ (up u n).toNat + 536870912 ↔ (n + 1) % 8 = 0 := by
  rw [up_toNat hu]
  unfold placeOf
  omega

/-- The same step inside a home. -/
theorem up_on {u : Nat} (hu : u < 16) {n : Nat} (hn : (n + 1) % 8 ≠ 0) : up u n + 536870912#32 = up u (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨e1, e2⟩ := placeOf_on hn
  have h1 := placeOf_le n
  rw [BitVec.toNat_add, up_toNat hu, up_toNat hu, e1, e2]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The step where a home ends: the 8 steps are gone, the number stands. -/
theorem up_end {u : Nat} (hu : u < 16) {n : Nat} (h16 : (n + 1) % 8 = 0) :
    (up u n + 536870912#32).toNat = u + 16 * placeOf n := by
  have h1 := placeOf_le n
  have h2 : n % 8 = 7 := by omega
  rw [BitVec.toNat_add, up_toNat hu, h2]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `cmpl $1040; jae`: the homes are used up. -/
theorem up_last {u : Nat} (hu : u < 16) {n : Nat} (h16 : (n + 1) % 8 = 0) :
    1040 ≤ (up u n + 536870912#32).toNat ↔ 528 ≤ n + 1 := by
  rw [up_end hu h16]
  unfold placeOf
  omega

/-- Then the count is the next step's already. -/
theorem up_stay {u : Nat} (hu : u < 16) {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : 528 ≤ n + 1) :
    up u n + 536870912#32 = up u (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨e1, e2⟩ := placeOf_stay hn h16
  rw [up_end hu h16, up_toNat hu, e1, e2, h16]

/-- `addl $16`: the next home's number. -/
theorem up_far {u : Nat} (hu : u < 16) {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    up u n + 536870912#32 + 16#32 = up u (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := placeOf_le n
  rw [BitVec.toNat_add, up_end hu h16, up_toNat hu, placeOf_far h16 hn, h16]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `movl; shrl $4`: the seed of the fold. -/
theorem up_seed {u : Nat} (hu : u < 16) {n : Nat} (h16 : n % 8 = 0) :
    BitVec.setWidth 64 (up u n >>> 4) = BitVec.ofNat 64 (placeOf n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := placeOf_le n
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, up_toNat hu, h16, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- `andl $15`: the units again. -/
theorem up_units {u : Nat} (hu : u < 16) (n : Nat) : up u n &&& 15#32 = BitVec.ofNat 32 u := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, up_toNat hu, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

/-! ### The count that goes down: the seed -/

/-- `520 - count, shrl $3`: the seed of the fold. -/
theorem left_seed {n : Nat} (hn : n ≤ 520) (h16 : n % 8 = 0) :
    BitVec.setWidth 64 ((520#32 - left n) >>> 3) = BitVec.ofNat 64 (placeOf n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub, ConLecheX86.Hand.Prove.Store.HotSeq.left_lo hn,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  unfold placeOf
  omega

end ConLecheX86.Prove.Store
