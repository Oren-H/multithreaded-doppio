import ConLecheX86.Prove.Store.Views

open Kraken.X64

namespace ConLecheX86.Prove.Kept

open ConLecheX86.Prove.Store (HC)

/-- The short hash's factor: `-1640531535` as the instruction extends it. -/
def HSH : BitVec 64 := 18446744072069020081#64

namespace Path

/-- The key times the `k`-th power of the factor. -/
def powH (h : Nat) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 h
  | k + 1 => powH h k * HSH

/-- The first place of the `k`-th scattered group. -/
def grp (lg h k : Nat) : Nat := (powH h k).toNat / 2 ^ 20 % 2 ^ lg / 16 * 16

/-- A node's own place: a node takes three units of the arena or more. -/
def own (lg h : Nat) : Nat := h / 2 % 2 ^ lg

/-- The number of places from a node's own one to the end of its group of 16. -/
def head (lg h : Nat) : Nat := 16 - own lg h % 16

/-- The `d`-th place of the path of a node. -/
def node (lg h d : Nat) : Nat :=
  (if d < head lg h then own lg h + d
    else if d < head lg h + 1024 then grp lg h ((d - head lg h) / 16 + 1) + (d - head lg h) % 16
    else grp lg h 64 + 16 + (d - head lg h - 1024)) % 2 ^ lg

/-- The `d`-th place from the top `lg` bits of `h * HC` on. -/
def line (lg h d : Nat) : Nat := ((HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg) + d) % 2 ^ lg

/-- **The `d`-th place of the path of `h`** in a table of `2 ^ lg` places of the kind `ord`. -/
def place (ord : Bool) (lg h d : Nat) : Nat := if ord then node lg h d else line lg h d

variable {ord : Bool} {lg h d : Nat}

theorem place_lt (ord : Bool) (lg h d : Nat) : place ord lg h d < 2 ^ lg := by
  unfold place node line
  split <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- From any place on, `n` steps round the table meet every place. -/
theorem ring_surj {n : Nat} (b : Nat) {i : Nat} (hi : i < n) : ∃ e, e < n ∧ (b + e) % n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  refine ⟨(i + n - b % n) % n, Nat.mod_lt _ hn, ?_⟩
  rw [Nat.add_mod_mod]
  have e : b + (i + n - b % n) = i + n * (b / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod b n
    have := Nat.mod_lt b hn
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem head_pos (lg h : Nat) : 1 ≤ head lg h := by unfold head; omega
theorem head_le (lg h : Nat) : head lg h ≤ 16 := by unfold head; omega

/-- **Every place is met.** -/
theorem place_surj (ord : Bool) (lg h : Nat) {i : Nat} (hi : i < 2 ^ lg) : ∃ d, d < 1040 + 2 ^ lg ∧ place ord lg h d = i := by
  cases ord with
  | false =>
    obtain ⟨e, he, h1⟩ := ring_surj ((HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg)) hi
    exact ⟨e, by omega, h1⟩
  | true =>
    obtain ⟨e, he, h1⟩ := ring_surj (grp lg h 64 + 16) hi
    have h2 := head_le lg h
    refine ⟨head lg h + 1024 + e, by omega, ?_⟩
    show node lg h (head lg h + 1024 + e) = i
    unfold node
    rw [if_neg (by omega), if_neg (by omega), show head lg h + 1024 + e - head lg h - 1024 = e by omega]
    exact h1

/-! ## A table without order -/

theorem place_line (lg h d : Nat) : place false lg h d = ((HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg) + d) % 2 ^ lg := rfl

theorem line_zero (h2 : lg ≤ 31) : place false lg h 0 = (HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg) := by
  rw [place_line, Nat.add_zero, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show lg + (64 - lg) = 64 by omega]
  exact BitVec.isLt _

theorem line_succ (lg h d : Nat) : place false lg h (d + 1) = (place false lg h d + 1) % 2 ^ lg := by
  rw [place_line, place_line, Nat.mod_add_mod, Nat.add_assoc]

/-! ## The path of a node -/

/-- A table of at least 16 places is a whole number of groups. -/
theorem pow_groups (h4 : 4 ≤ lg) : 2 ^ lg = 16 * 2 ^ (lg - 4) := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 + (lg - 4) = lg by omega]

theorem own_lt (lg h : Nat) : own lg h < 2 ^ lg := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- In the first group: the places behind the node's own. -/
theorem node_head (h4 : 4 ≤ lg) (hd : d < head lg h) : place true lg h d = own lg h + d := by
  show node lg h d = _
  unfold node
  rw [if_pos hd, Nat.mod_eq_of_lt]
  have h1 := own_lt lg h
  have h2 := pow_groups h4
  unfold head at hd
  omega

theorem node_zero (h4 : 4 ≤ lg) : place true lg h 0 = own lg h := node_head h4 (head_pos lg h)

theorem grp_le (h4 : 4 ≤ lg) (h k : Nat) : grp lg h k + 16 ≤ 2 ^ lg := by
  have h1 : (powH h k).toNat / 2 ^ 20 % 2 ^ lg < 2 ^ lg := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 := pow_groups h4
  unfold grp
  omega

/-- **In the scattered groups**: place `r` of the `k`-th (`k` from 0). -/
theorem node_grp (h4 : 4 ≤ lg) {k r : Nat} (hk : k < 64) (hr : r < 16) :
    place true lg h (head lg h + 16 * k + r) = grp lg h (k + 1) + r := by
  have h1 := grp_le h4 h (k + 1)
  show node lg h _ = _
  unfold node
  rw [if_neg (by omega), if_pos (by omega), show (head lg h + 16 * k + r - head lg h) / 16 = k by omega,
    show (head lg h + 16 * k + r - head lg h) % 16 = r by omega, Nat.mod_eq_of_lt (by omega)]

/-- **Behind the last group** the path goes round the table. -/
theorem node_ring (lg h e : Nat) : place true lg h (head lg h + 1024 + e) = (grp lg h 64 + 16 + e) % 2 ^ lg := by
  show node lg h _ = _
  unfold node
  rw [if_neg (by omega), if_neg (by omega), show head lg h + 1024 + e - head lg h - 1024 = e by omega]

/-! ## As the text computes them -/

/-- A number masked by the table's mask of byte offsets. -/
theorem mask_toNat (x : BitVec 64) (h2 : lg ≤ 31) : (x &&& BitVec.ofNat 64 ((2 ^ lg - 1) * 8)).toNat = 8 * (x.toNat / 8 % 2 ^ lg) := by
  have hp : 2 ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) h2
  have h1 : 1 ≤ 2 ^ lg := Nat.one_le_two_pow
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : (2 ^ lg - 1) * 8 = (2 ^ lg - 1) <<< 3 := by rw [Nat.shiftLeft_eq]
  have e2 : x.toNat = (x.toNat >>> 3) <<< 3 ||| x.toNat % 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (show x.toNat % 8 < 2 ^ 3 by omega), Nat.shiftLeft_eq]
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show 8 * (x.toNat / 8 % 2 ^ lg) = (x.toNat / 8 % 2 ^ lg) <<< 3 by rw [Nat.shiftLeft_eq]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, show x.toNat / 8 = x.toNat >>> 3 from (Nat.shiftRight_eq_div_pow _ 3).symm, Nat.testBit_shiftRight]
  by_cases h3 : 3 ≤ i
  · simp only [h3, decide_true, Bool.true_and, show 3 + (i - 3) = i by omega]
    exact Bool.and_comm _ _
  · simp only [h3, decide_false, Bool.false_and, Bool.and_false]

/-- **The first look**: `leaq (,%r,4), %rax; andq mask, %rax`. -/
theorem own_bytes {r : BitVec 64} (hr : r.toNat = h) (h32 : h < 2 ^ 32) (h2 : lg ≤ 31) (h4 : 4 ≤ lg) :
    ((r * 4#64) &&& BitVec.ofNat 64 ((2 ^ lg - 1) * 8)).toNat = 8 * place true lg h 0 := by
  rw [mask_toNat _ h2, node_zero h4]
  unfold own
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h * (4 % 2 ^ 64) < 2 ^ 64 by omega), show h * (4 % 2 ^ 64) / 8 = h / 2 by omega]

/-- **`testb $127`**: zero where a group ends. -/
theorem low7 {r : BitVec 64} {q : Nat} (hr : r.toNat = 8 * q) : BitVec.setWidth 8 r &&& 127#8 = 0#8 ↔ q % 16 = 0 := by
  have e : (BitVec.setWidth 8 r &&& 127#8).toNat = 8 * q % 128 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (127#8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hr]
    omega
  constructor
  · intro h0
    rw [h0] at e
    have : (0#8).toNat = 0 := rfl
    omega
  · intro h0
    apply BitVec.eq_of_toNat_eq
    rw [e]
    show _ = 0
    omega

end Path

end ConLecheX86.Prove.Kept
