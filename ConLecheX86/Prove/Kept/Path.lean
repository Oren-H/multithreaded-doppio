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

def turn1 : Nat := 640
def turn2 : Nat := 1280
def turnX : Nat := 1920

@[irreducible] def own (c lg h : Nat) : Nat := (h / 2 + c) % 2 ^ lg

/-- The number of places from a node's own one to the end of its group of 16. -/
def head (c lg h : Nat) : Nat := 16 - own c lg h % 16

/-- The `d`-th place of the path of a node. -/
def node (c lg h d : Nat) : Nat :=
  (if d < head c lg h then own c lg h + d
    else if d < head c lg h + 1024 then grp lg h ((d - head c lg h) / 16 + 1) + (d - head c lg h) % 16
    else grp lg h 64 + 16 + (d - head c lg h - 1024)) % 2 ^ lg

/-- The `d`-th place from the top `lg` bits of `h * HC` on. -/
def line (lg h d : Nat) : Nat := ((HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg) + d) % 2 ^ lg

/-- **The `d`-th place of the path of `h`** in a table of `2 ^ lg` places of the kind `ord`. -/
def place (ord : Option Nat) (lg h d : Nat) : Nat :=
  match ord with
  | some c => node c lg h d
  | none => line lg h d

variable {ord : Option Nat} {c lg h d : Nat}

theorem place_lt (ord : Option Nat) (lg h d : Nat) : place ord lg h d < 2 ^ lg := by
  cases ord <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- From any place on, `n` steps round the table meet every place. -/
theorem ring_surj {n : Nat} (b : Nat) {i : Nat} (hi : i < n) : ∃ e, e < n ∧ (b + e) % n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  refine ⟨(i + n - b % n) % n, Nat.mod_lt _ hn, ?_⟩
  rw [Nat.add_mod_mod]
  have e : b + (i + n - b % n) = i + n * (b / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod b n
    have := Nat.mod_lt b hn
    lia
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem head_pos (c lg h : Nat) : 1 ≤ head c lg h := by unfold head; lia
theorem head_le (c lg h : Nat) : head c lg h ≤ 16 := by unfold head; lia

/-- **Every place is met.** -/
theorem place_surj (ord : Option Nat) (lg h : Nat) {i : Nat} (hi : i < 2 ^ lg) : ∃ d, d < 1040 + 2 ^ lg ∧ place ord lg h d = i := by
  cases ord with
  | none =>
    obtain ⟨e, he, h1⟩ := ring_surj ((HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg)) hi
    exact ⟨e, by lia, h1⟩
  | some c =>
    obtain ⟨e, he, h1⟩ := ring_surj (grp lg h 64 + 16) hi
    have h2 := head_le c lg h
    refine ⟨head c lg h + 1024 + e, by lia, ?_⟩
    show node c lg h (head c lg h + 1024 + e) = i
    unfold node
    rw [if_neg (by lia), if_neg (by lia), show head c lg h + 1024 + e - head c lg h - 1024 = e by lia]
    exact h1

/-! ## A table without order -/

theorem place_line (lg h d : Nat) : place none lg h d = ((HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg) + d) % 2 ^ lg := rfl

theorem line_zero (h2 : lg ≤ 31) : place none lg h 0 = (HC * BitVec.ofNat 64 h).toNat / 2 ^ (64 - lg) := by
  rw [place_line, Nat.add_zero, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show lg + (64 - lg) = 64 by lia]
  exact BitVec.isLt _

theorem line_succ (lg h d : Nat) : place none lg h (d + 1) = (place none lg h d + 1) % 2 ^ lg := by
  rw [place_line, place_line, Nat.mod_add_mod, Nat.add_assoc]

/-! ## The path of a node -/

/-- A table of at least 16 places is a whole number of groups. -/
theorem pow_groups (h4 : 4 ≤ lg) : 2 ^ lg = 16 * 2 ^ (lg - 4) := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 + (lg - 4) = lg by lia]

theorem own_lt (c lg h : Nat) : own c lg h < 2 ^ lg := by unfold own; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- In the first group: the places behind the node's own. -/
theorem node_head (h4 : 4 ≤ lg) (hd : d < head c lg h) : place (some c) lg h d = own c lg h + d := by
  show node c lg h d = _
  unfold node
  rw [if_pos hd, Nat.mod_eq_of_lt]
  have h1 := own_lt c lg h
  have h2 := pow_groups h4
  unfold head at hd
  lia

theorem node_zero (h4 : 4 ≤ lg) : place (some c) lg h 0 = own c lg h := node_head h4 (head_pos c lg h)

theorem grp_le (h4 : 4 ≤ lg) (h k : Nat) : grp lg h k + 16 ≤ 2 ^ lg := by
  have h1 : (powH h k).toNat / 2 ^ 20 % 2 ^ lg < 2 ^ lg := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 := pow_groups h4
  unfold grp
  lia

/-- **In the scattered groups**: place `r` of the `k`-th (`k` from 0). -/
theorem node_grp (h4 : 4 ≤ lg) {k r : Nat} (hk : k < 64) (hr : r < 16) :
    place (some c) lg h (head c lg h + 16 * k + r) = grp lg h (k + 1) + r := by
  have h1 := grp_le h4 h (k + 1)
  show node c lg h _ = _
  unfold node
  rw [if_neg (by lia), if_pos (by lia), show (head c lg h + 16 * k + r - head c lg h) / 16 = k by lia,
    show (head c lg h + 16 * k + r - head c lg h) % 16 = r by lia, Nat.mod_eq_of_lt (by lia)]

/-- **Behind the last group** the path goes round the table. -/
theorem node_ring (c lg h e : Nat) : place (some c) lg h (head c lg h + 1024 + e) = (grp lg h 64 + 16 + e) % 2 ^ lg := by
  show node c lg h _ = _
  unfold node
  rw [if_neg (by lia), if_neg (by lia), show head c lg h + 1024 + e - head c lg h - 1024 = e by lia]

/-! ## As the text computes them -/

/-- A number masked by the table's mask of byte offsets. -/
theorem mask_toNat (x : BitVec 64) (h2 : lg ≤ 31) : (x &&& BitVec.ofNat 64 ((2 ^ lg - 1) * 8)).toNat = 8 * (x.toNat / 8 % 2 ^ lg) := by
  have hp : 2 ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) h2
  have h1 : 1 ≤ 2 ^ lg := Nat.one_le_two_pow
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have e : (2 ^ lg - 1) * 8 = (2 ^ lg - 1) <<< 3 := by rw [Nat.shiftLeft_eq]
  have e2 : x.toNat = (x.toNat >>> 3) <<< 3 ||| x.toNat % 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (show x.toNat % 8 < 2 ^ 3 by lia), Nat.shiftLeft_eq]
    lia
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show 8 * (x.toNat / 8 % 2 ^ lg) = (x.toNat / 8 % 2 ^ lg) <<< 3 by rw [Nat.shiftLeft_eq]; lia,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, show x.toNat / 8 = x.toNat >>> 3 from (Nat.shiftRight_eq_div_pow _ 3).symm, Nat.testBit_shiftRight]
  by_cases h3 : 3 ≤ i
  · simp only [h3, decide_true, Bool.true_and, show 3 + (i - 3) = i by lia]
    exact Bool.and_comm _ _
  · simp only [h3, decide_false, Bool.false_and, Bool.and_false]

theorem own_bytes {r D : BitVec 64} (hD : D.toNat = 8 * c) (hc : c < 2 ^ 31) (hr : r.toNat = h) (h32 : h < 2 ^ 32) (h2 : lg ≤ 31) (h4 : 4 ≤ lg) :
    ((r * 4#64 + D) &&& BitVec.ofNat 64 ((2 ^ lg - 1) * 8)).toNat = 8 * place (some c) lg h 0 := by
  rw [mask_toNat _ h2, node_zero h4]
  unfold own
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr, hD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h * (4 % 2 ^ 64) < 2 ^ 64 by lia),
    Nat.mod_eq_of_lt (show h * (4 % 2 ^ 64) + 8 * c < 2 ^ 64 by lia), show (h * (4 % 2 ^ 64) + 8 * c) / 8 = h / 2 + c by lia]

/-- **`testb $127`**: zero where a group ends. -/
theorem low7 {r : BitVec 64} {q : Nat} (hr : r.toNat = 8 * q) : BitVec.setWidth 8 r &&& 127#8 = 0#8 ↔ q % 16 = 0 := by
  have e : (BitVec.setWidth 8 r &&& 127#8).toNat = 8 * q % 128 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (127#8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hr]
    lia
  constructor
  · intro h0
    rw [h0] at e
    have : (0#8).toNat = 0 := rfl
    lia
  · intro h0
    apply BitVec.eq_of_toNat_eq
    rw [e]
    show _ = 0
    lia

end Path

end ConLecheX86.Prove.Kept
