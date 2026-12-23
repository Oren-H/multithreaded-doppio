import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86.Prove.Env.Halves

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Env.Halves (halves join32 halves_join length_halves words_halves halves_append)

namespace ConLecheX86.Prove.Cap16.RecMem

open ConLecheX86.Prove.Cap16

variable [XHost]

/-- The store layer's run of 32-bit cells (the one `FireCells` uses). -/
local notation "P32" => ConLecheX86.Prove.Store.pointsToWords32

/-! ## Two runs of 32-bit cells, one meaning -/

/-- Two offsets in a row are one offset. -/
theorem addN (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-! ## The rules -/

/-- A rule's four `u32` words in memory order: ctor, nfields, rhs, fire. -/
def ruleU32 (r : Rule) : List (BitVec 32) := [r.ctor, r.nfields, r.rhs, r.fire]

theorem ruleCells_eq (a : BitVec 64) (rs : List Rule) :
    RuleCells a rs = P32 a (rs.flatMap ruleU32) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons]
    simp only [RuleCells, ruleU32, List.cons_append, List.nil_append,
      ConLecheX86.Prove.Store.pointsToWords32_cons, ih, addN, Nat.reduceAdd]

/-- The rules read from a run of `u32` words, four words a rule. -/
def rulesFrom : List (BitVec 32) → Nat → List Rule
  | _, 0 => []
  | a :: b :: c :: d :: l, n + 1 => ⟨a, b, c, d⟩ :: rulesFrom l n
  | _, _ + 1 => []

/-- **What `rulesFrom` reads**: the first `4 n` words, as `n` rules. -/
theorem rulesFrom_spec : ∀ (l : List (BitVec 32)) (n : Nat), 4 * n ≤ l.length →
    (rulesFrom l n).flatMap ruleU32 = l.take (4 * n) ∧ (rulesFrom l n).length = n
  | _, 0, _ => by simp [rulesFrom]
  | [], n + 1, h => by simp only [List.length_nil] at h; omega
  | [_], n + 1, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], n + 1, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _], n + 1, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | a :: b :: c :: d :: l, n + 1, h => by
    simp only [List.length_cons] at h
    obtain ⟨h1, h2⟩ := rulesFrom_spec l n (by omega)
    refine ⟨?_, ?_⟩
    · rw [show 4 * (n + 1) = 4 * n + 4 by omega]
      simp only [rulesFrom, List.flatMap_cons, ruleU32, h1, List.cons_append, List.nil_append]
      rfl
    · simp only [rulesFrom, List.length_cons, h2]

/-! ## The fire record -/

def padLen (n : Nat) : Nat := 2 * ((n + 1) / 2) - n

/-- **The pad cells of a record of this kind**:
kinds 1 and 2 round their levels up to a whole word; any other kind's run is its kind word alone. -/
def padK (f : Fire) : Nat :=
  if f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2 then padLen f.lev.length else 0

theorem padK_lev12 {f : Fire} (h : f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2) :
    padK f = padLen f.lev.length := by
  unfold padK; rw [if_pos h]

theorem padK_other {f : Fire} (h1 : f.kind.toNat % 256 ≠ 1) (h2 : f.kind.toNat % 256 ≠ 2) : padK f = 0 := by
  unfold padK; rw [if_neg (fun h => h.elim h1 h2)]

/-- The run of a kind-1 (`.nested`) record: kind, level count, the levels, the pad, the pin count, the pins. -/
def fireU32One (f : Fire) (pad : List (BitVec 32)) : List (BitVec 32) :=
  f.kind :: BitVec.ofNat 32 f.lev.length :: (f.lev ++ (pad ++ (BitVec.ofNat 32 f.pins.length :: f.pins)))

/-- The run of a kind-2 (`.levels`) record: kind, level count, the levels, the pad. -/
def fireU32Two (f : Fire) (pad : List (BitVec 32)) : List (BitVec 32) :=
  f.kind :: BitVec.ofNat 32 f.lev.length :: (f.lev ++ pad)

def fireU32 (f : Fire) (pad : List (BitVec 32)) : List (BitVec 32) :=
  if f.kind.toNat % 256 = 1 then fireU32One f pad
  else if f.kind.toNat % 256 = 2 then fireU32Two f pad
  else [f.kind, BitVec.ofNat 32 f.lev.length]

theorem fireU32_one {f : Fire} (pad : List (BitVec 32)) (h : f.kind.toNat % 256 = 1) :
    fireU32 f pad = fireU32One f pad := by
  unfold fireU32; rw [if_pos h]

theorem fireU32_two {f : Fire} (pad : List (BitVec 32)) (h : f.kind.toNat % 256 = 2) :
    fireU32 f pad = fireU32Two f pad := by
  unfold fireU32; rw [if_neg (show f.kind.toNat % 256 ≠ 1 by omega), if_pos h]

theorem fireU32_other {f : Fire} (pad : List (BitVec 32)) (h1 : f.kind.toNat % 256 ≠ 1)
    (h2 : f.kind.toNat % 256 ≠ 2) : fireU32 f pad = [f.kind, BitVec.ofNat 32 f.lev.length] := by
  unfold fireU32; rw [if_neg h1, if_neg h2]

theorem length_fireU32 (f : Fire) (pad : List (BitVec 32)) :
    (fireU32 f pad).length =
      if f.kind.toNat % 256 = 1 then 3 + f.lev.length + pad.length + f.pins.length
      else if f.kind.toNat % 256 = 2 then 2 + f.lev.length + pad.length else 2 := by
  by_cases h1 : f.kind.toNat % 256 = 1
  · rw [fireU32_one pad h1, if_pos h1]
    simp only [fireU32One, List.length_cons, List.length_append]; omega
  · by_cases h2 : f.kind.toNat % 256 = 2
    · rw [fireU32_two pad h2, if_neg h1, if_pos h2]
      simp only [fireU32Two, List.length_cons, List.length_append]; omega
    · rw [fireU32_other pad h1 h2, if_neg h1, if_neg h2]; rfl

/-- Two records of one kind with the same counts have runs of one length. -/
theorem length_fireU32_congr {f f' : Fire} (pad : List (BitVec 32)) (hk : f'.kind = f.kind)
    (hlv : f'.lev.length = f.lev.length) (hpn : f'.pins.length = f.pins.length) :
    (fireU32 f' pad).length = (fireU32 f pad).length := by
  rw [length_fireU32, length_fireU32, hk, hlv, hpn]

theorem length_fireU32_lev12 {f : Fire} (pad : List (BitVec 32))
    (h : f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2) :
    2 + f.lev.length + pad.length ≤ (fireU32 f pad).length := by
  rw [length_fireU32]
  rcases h with h | h
  · rw [if_pos h]; omega
  · rw [if_neg (show f.kind.toNat % 256 ≠ 1 by omega), if_pos h]; omega

theorem ac_pad (A B L Pd Pc Pn : SepProp) :
    (A ∗ (B ∗ (L ∗ (Pd ∗ (Pc ∗ Pn))))) = ((A ∗ (B ∗ (L ∗ (Pc ∗ Pn)))) ∗ Pd) := by
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_left_comm Pd Pc Pn,
    sepConj_comm Pd Pn]

theorem fireCells_eq (a : BitVec 64) (f : Fire) (pad : List (BitVec 32)) (hp : pad.length = padK f) :
    P32 a (fireU32 f pad) = FireCells a f ∗ P32 (a + BitVec.ofNat 64 (8 + 4 * f.lev.length)) pad := by
  have e1 : a + 4#64 + 4#64 = a + 8#64 := by rw [addN]
  have e2 : a + 8#64 + BitVec.ofNat 64 (4 * f.lev.length) = a + BitVec.ofNat 64 (8 + 4 * f.lev.length) := by
    rw [addN]
  by_cases h1 : f.kind.toNat % 256 = 1
  · rw [padK_lev12 (Or.inl h1)] at hp
    have e3 : a + BitVec.ofNat 64 (8 + 4 * f.lev.length) + BitVec.ofNat 64 (4 * pad.length) =
        a + BitVec.ofNat 64 f.pinOff := by
      rw [addN]; congr 2; simp only [Fire.pinOff, hp, padLen]; omega
    have e4 : a + BitVec.ofNat 64 f.pinOff + 4#64 = a + BitVec.ofNat 64 (f.pinOff + 4) := by rw [addN]
    rw [fireU32_one pad h1, FireCells_one h1]
    simp only [fireU32One, ConLecheX86.Prove.Store.pointsToWords32_cons,
      ConLecheX86.Prove.Store.pointsToWords32_append]
    rw [e1, e2, e3, e4]
    exact ac_pad _ _ _ _ _ _
  · by_cases h2 : f.kind.toNat % 256 = 2
    · rw [fireU32_two pad h2, FireCells_two h2]
      simp only [fireU32Two, ConLecheX86.Prove.Store.pointsToWords32_cons,
        ConLecheX86.Prove.Store.pointsToWords32_append]
      rw [e1, e2]
      simp only [sepConj_assoc]
    · rw [padK_other h1 h2, List.length_eq_zero_iff] at hp
      subst hp
      rw [fireU32_other _ h1 h2, FireCells_other h1 h2]
      simp only [ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil,
        sepConj_emp, sepConj_assoc]

/-- A kind-1 record read from its cells after the kind cell `a` and the count cell `b`. -/
def fireFromOne (a b : BitVec 32) (r : List (BitVec 32)) : Fire × List (BitVec 32) × Nat :=
  (⟨a, r.take b.toNat,
      (r.drop (b.toNat + padLen b.toNat + 1)).take (r.getD (b.toNat + padLen b.toNat) 0).toNat⟩,
    (r.drop b.toNat).take (padLen b.toNat),
    2 + (b.toNat + padLen b.toNat + 1 + (r.getD (b.toNat + padLen b.toNat) 0).toNat))

/-- A kind-2 record: its levels and its pad, no pin count, no pins. -/
def fireFromTwo (a b : BitVec 32) (r : List (BitVec 32)) : Fire × List (BitVec 32) × Nat :=
  (⟨a, r.take b.toNat, []⟩, (r.drop b.toNat).take (padLen b.toNat), 2 + (b.toNat + padLen b.toNat))

def fireFrom : List (BitVec 32) → Fire × List (BitVec 32) × Nat
  | a :: b :: r =>
    if a.toNat % 256 = 1 then fireFromOne a b r
    else if a.toNat % 256 = 2 then fireFromTwo a b r
    else (⟨a, List.replicate b.toNat 0, []⟩, [], 2)
  | _ => (⟨0, [], []⟩, [], 0)

theorem fireFrom_one {a b : BitVec 32} (r : List (BitVec 32)) (h : a.toNat % 256 = 1) :
    fireFrom (a :: b :: r) = fireFromOne a b r := by
  simp only [fireFrom]; rw [if_pos h]

theorem fireFrom_two {a b : BitVec 32} (r : List (BitVec 32)) (h : a.toNat % 256 = 2) :
    fireFrom (a :: b :: r) = fireFromTwo a b r := by
  simp only [fireFrom]; rw [if_neg (show a.toNat % 256 ≠ 1 by omega), if_pos h]

theorem fireFrom_other {a b : BitVec 32} (r : List (BitVec 32)) (h1 : a.toNat % 256 ≠ 1)
    (h2 : a.toNat % 256 ≠ 2) : fireFrom (a :: b :: r) = (⟨a, List.replicate b.toNat 0, []⟩, [], 2) := by
  simp only [fireFrom]; rw [if_neg h1, if_neg h2]

/-- The record read keeps the kind cell. -/
theorem fireFrom_kind (a b : BitVec 32) (r : List (BitVec 32)) : (fireFrom (a :: b :: r)).1.kind = a := by
  by_cases h1 : a.toNat % 256 = 1
  · rw [fireFrom_one r h1]; rfl
  · by_cases h2 : a.toNat % 256 = 2
    · rw [fireFrom_two r h2]; rfl
    · rw [fireFrom_other r h1 h2]

theorem drop_drop' (r : List (BitVec 32)) (i j : Nat) : (r.drop i).drop j = r.drop (i + j) := by
  simp only [List.drop_drop] <;> ac_rfl

theorem take_cons_getD (l : List (BitVec 32)) (i m : Nat) (h : i < l.length) :
    (l.drop i).take (m + 1) = l.getD i 0 :: (l.drop (i + 1)).take m := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

theorem take_four (r : List (BitVec 32)) (L pl P : Nat) (h : L + pl + 1 + P ≤ r.length) :
    r.take (L + pl + 1 + P) =
      r.take L ++ ((r.drop L).take pl ++ (r.getD (L + pl) 0 :: (r.drop (L + pl + 1)).take P)) := by
  rw [show L + pl + 1 + P = L + (pl + (P + 1)) by omega, List.take_add, List.take_add, drop_drop',
    take_cons_getD r (L + pl) P (by omega)]

theorem take_cons2 (a b : BitVec 32) (r : List (BitVec 32)) (n : Nat) :
    (a :: b :: r).take (2 + n) = a :: b :: r.take n := by
  rw [Nat.add_comm]; rfl

/-- **What `fireFrom` reads**: its run of cells is the first cells of `l`, as many as it says it occupies,
and its pad has the pad's length for its kind. -/
theorem fireFrom_spec (l : List (BitVec 32)) (h2 : 2 ≤ l.length) (h : (fireFrom l).2.2 ≤ l.length) :
    fireU32 (fireFrom l).1 (fireFrom l).2.1 = l.take (fireFrom l).2.2 ∧
      (fireFrom l).2.1.length = padK (fireFrom l).1 := by
  match l, h2, h with
  | a :: b :: r, _, h =>
    simp only [List.length_cons] at h
    by_cases h1 : a.toNat % 256 = 1
    · have hk : (fireFrom (a :: b :: r)).1.kind.toNat % 256 = 1 := by rw [fireFrom_kind]; exact h1
      rw [fireU32_one _ hk, padK_lev12 (Or.inl hk)]
      rw [fireFrom_one r h1] at h ⊢
      simp only [fireFromOne] at h ⊢
      have hL : (r.take b.toNat).length = b.toNat := by rw [List.length_take]; omega
      have hP : ((r.drop (b.toNat + padLen b.toNat + 1)).take
          (r.getD (b.toNat + padLen b.toNat) 0).toNat).length = (r.getD (b.toNat + padLen b.toNat) 0).toNat := by
        rw [List.length_take, List.length_drop]; omega
      have hpd : ((r.drop b.toNat).take (padLen b.toNat)).length = padLen b.toNat := by
        rw [List.length_take, List.length_drop]; omega
      refine ⟨?_, by rw [hpd, hL]⟩
      rw [fireU32One, hL, hP, BitVec.ofNat_toNat, BitVec.ofNat_toNat, take_cons2, take_four r _ _ _ (by omega)]
      simp only [BitVec.setWidth_eq]
    · by_cases h2' : a.toNat % 256 = 2
      · have hk : (fireFrom (a :: b :: r)).1.kind.toNat % 256 = 2 := by rw [fireFrom_kind]; exact h2'
        rw [fireU32_two _ hk, padK_lev12 (Or.inr hk)]
        rw [fireFrom_two r h2'] at h ⊢
        simp only [fireFromTwo] at h ⊢
        have hL : (r.take b.toNat).length = b.toNat := by rw [List.length_take]; omega
        have hpd : ((r.drop b.toNat).take (padLen b.toNat)).length = padLen b.toNat := by
          rw [List.length_take, List.length_drop]; omega
        refine ⟨?_, by rw [hpd, hL]⟩
        rw [fireU32Two, hL, BitVec.ofNat_toNat, take_cons2, List.take_add]
        simp only [BitVec.setWidth_eq]
      · have hk1 : (fireFrom (a :: b :: r)).1.kind.toNat % 256 ≠ 1 := by rw [fireFrom_kind]; exact h1
        have hk2 : (fireFrom (a :: b :: r)).1.kind.toNat % 256 ≠ 2 := by rw [fireFrom_kind]; exact h2'
        rw [fireU32_other _ hk1 hk2, padK_other hk1 hk2, fireFrom_other r h1 h2']
        refine ⟨?_, rfl⟩
        show [a, BitVec.ofNat 32 (List.replicate b.toNat (0 : BitVec 32)).length] = [a, b]
        rw [List.length_replicate, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The carve and the join -/

theorem length_rules (rs : List Rule) : (rs.flatMap ruleU32).length = 4 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.flatMap_cons, List.length_append, ih, ruleU32, List.length_cons,
      List.length_nil]; omega

open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env (u32At)

/-- Half `m` of the words: word `m / 2`, its low half for even `m`. No bound needed: past the end both are 0. -/
theorem halves_getD' : ∀ (ws : List (BitVec 64)) (m : Nat),
    (halves ws).getD m 0 = (ws.getD (m / 2) 0).extractLsb' (32 * (m % 2)) 32
  | [], m => by apply BitVec.eq_of_toNat_eq; simp [halves, BitVec.extractLsb'_toNat]
  | w :: ws, 0 => rfl
  | w :: ws, 1 => rfl
  | w :: ws, m + 2 => by
    have e : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [e, show (m + 2) % 2 = m % 2 by omega]
    show (halves ws).getD m 0 = (ws.getD (m / 2) 0).extractLsb' (32 * (m % 2)) 32
    exact halves_getD' ws m

/-- A half as a number is the word's `fld`. -/
theorem toNat_half (ws : List (BitVec 64)) (m : Nat) :
    ((halves ws).getD m 0).toNat = fld (ws.getD (m / 2) 0) (32 * (m % 2)) 32 := by
  rw [halves_getD', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; rfl

/-- **Half `2 p + m` is `u32At ws p m`.** -/
theorem toNat_half_u32At (ws : List (BitVec 64)) (p m : Nat) :
    ((halves ws).getD (2 * p + m) 0).toNat = u32At ws p m := by
  rw [toNat_half, show (2 * p + m) / 2 = p + m / 2 by omega, show (2 * p + m) % 2 = m % 2 by omega]; rfl

/-- The low and the high half of word `j`. -/
theorem toNat_half_lo (ws : List (BitVec 64)) (j : Nat) :
    ((halves ws).getD (2 * j) 0).toNat = fld (ws.getD j 0) 0 32 := by
  rw [toNat_half, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega]

theorem toNat_half_hi (ws : List (BitVec 64)) (j : Nat) :
    ((halves ws).getD (2 * j + 1) 0).toNat = fld (ws.getD j 0) 32 32 := by
  rw [toNat_half, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]

theorem getD_drop' (l : List (BitVec 32)) (i j : Nat) : (l.drop i).getD j 0 = l.getD (i + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem fireFrom_cons (l : List (BitVec 32)) (h : 2 ≤ l.length) :
    fireFrom l = fireFrom (l.getD 0 0 :: l.getD 1 0 :: l.drop 2) := by
  match l, h with
  | a :: b :: r, _ => rfl

theorem getD_take_lt (xs : List (BitVec 32)) (n i : Nat) (h : i < n) : (xs.take n).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

/-- The fire record read at word `f` of `ws`: its halves from `2 f` on. -/
abbrev fireAt (ws : List (BitVec 64)) (f : Nat) : Fire × List (BitVec 32) × Nat :=
  fireFrom ((halves ws).drop (2 * f))

/-- Its level count, as `CRecOK`'s `FireAt` reads it: the high half of word `f`. -/
abbrev fireLev (ws : List (BitVec 64)) (f : Nat) : Nat := u32At ws f 1

/-- The word of its pin list: after the levels, padded to a whole word. -/
abbrev firePinW (ws : List (BitVec 64)) (f : Nat) : Nat := f + 1 + (fireLev ws f + 1) / 2

theorem half_at (ws : List (BitVec 64)) (f k : Nat) :
    (((halves ws).drop (2 * f)).getD k 0).toNat = u32At ws f k := by
  rw [getD_drop', toNat_half_u32At]

theorem pad_add (L : Nat) : L + padLen L = 2 * ((L + 1) / 2) := by unfold padLen; omega

/-- **The kind cell** is `u32At ws f 0` (its low byte is `FireAt`'s kind byte). -/
theorem fireAt_kind (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length) :
    (fireAt ws f).1.kind.toNat = u32At ws f 0 := by
  rw [fireAt, fireFrom_cons _ (by rw [List.length_drop]; omega), fireFrom_kind]
  exact half_at ws f 0

/-- The low byte of the kind cell is the view's kind byte. -/
theorem kb_u32At (ws : List (BitVec 64)) (f : Nat) : u32At ws f 0 % 256 = fld (ws.getD f 0) 0 8 := by
  have e32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have e8 : (2 : Nat) ^ 8 = 256 := rfl
  simp only [u32At, ConLecheX86.Prove.Store.fld, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one, e32, e8]
  omega

theorem fireAt_kb (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length) :
    (fireAt ws f).1.kind.toNat % 256 = fld (ws.getD f 0) 0 8 := by
  rw [fireAt_kind ws f h, kb_u32At]

/-- The kind byte of the cell list, from the view's. -/
theorem kb_half (ws : List (BitVec 64)) (f : Nat) :
    (((halves ws).drop (2 * f)).getD 0 0).toNat % 256 = fld (ws.getD f 0) 0 8 := by
  rw [half_at ws f 0, kb_u32At]

/-- At kind 1 or 2 the levels are the cells after the two count cells, as many as the count says. -/
theorem fireFrom_lev {a b : BitVec 32} (r : List (BitVec 32)) (h : a.toNat % 256 = 1 ∨ a.toNat % 256 = 2) :
    (fireFrom (a :: b :: r)).1.lev = r.take b.toNat := by
  rcases h with h | h
  · rw [fireFrom_one r h]; rfl
  · rw [fireFrom_two r h]; rfl

/-- **The levels**: as many as the high half of word `f` says, each `u32At ws (f + 1) i`. -/
theorem fireAt_lev (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (hx : 2 * f + 2 + fireLev ws f ≤ (halves ws).length)
    (hk : fld (ws.getD f 0) 0 8 = 1 ∨ fld (ws.getD f 0) 0 8 = 2) :
    (fireAt ws f).1.lev.length = fireLev ws f ∧
      ∀ i, i < fireLev ws f → ((fireAt ws f).1.lev.getD i 0).toNat = u32At ws (f + 1) i := by
  have hL : (((halves ws).drop (2 * f)).getD 1 0).toNat = fireLev ws f := half_at ws f 1
  rw [← kb_half ws f] at hk
  rw [fireAt, fireFrom_cons _ (by rw [List.length_drop]; omega), fireFrom_lev _ hk, hL]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [List.length_take, List.length_drop, List.length_drop]; omega
  · rw [getD_take_lt _ _ _ hi, drop_drop', getD_drop', show 2 * f + 2 + i = 2 * (f + 1) + i by omega,
      toNat_half_u32At]

/-- **The pins**: as many as `u32At ws (firePinW ws f) 0` says, pin `i` at `u32At ws (firePinW ws f) (i + 1)`. -/
theorem fireAt_pins (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (hx : 2 * f + (fireAt ws f).2.2 ≤ (halves ws).length) (hk : fld (ws.getD f 0) 0 8 = 1) :
    (fireAt ws f).1.pins.length = u32At ws (firePinW ws f) 0 ∧
      ∀ i, i < u32At ws (firePinW ws f) 0 →
        ((fireAt ws f).1.pins.getD i 0).toNat = u32At ws (firePinW ws f) (i + 1) := by
  have hL : (((halves ws).drop (2 * f)).getD 1 0).toNat = fireLev ws f := half_at ws f 1
  have hP : ((((halves ws).drop (2 * f)).drop 2).getD (fireLev ws f + padLen (fireLev ws f)) 0).toNat =
      u32At ws (firePinW ws f) 0 := by
    rw [drop_drop', getD_drop', show 2 * f + 2 + (fireLev ws f + padLen (fireLev ws f)) =
      2 * firePinW ws f + 0 by rw [pad_add]; unfold firePinW; omega, toNat_half_u32At]
  rw [← kb_half ws f] at hk
  rw [fireAt, fireFrom_cons _ (by rw [List.length_drop]; omega), fireFrom_one _ hk] at hx ⊢
  simp only [fireFromOne, hL] at hx ⊢
  rw [hP] at hx ⊢
  refine ⟨?_, fun i hi => ?_⟩
  · rw [List.length_take, List.length_drop, List.length_drop, List.length_drop]; omega
  · rw [getD_take_lt _ _ _ hi, drop_drop', drop_drop', getD_drop',
      show 2 * f + (2 + (fireLev ws f + padLen (fireLev ws f) + 1)) + i = 2 * firePinW ws f + (i + 1) by
        rw [show 2 * f + (2 + (fireLev ws f + padLen (fireLev ws f) + 1)) + i =
          2 * f + 2 + (fireLev ws f + padLen (fireLev ws f)) + (i + 1) by omega, pad_add]
        unfold firePinW; omega,
      toNat_half_u32At]

end ConLecheX86.Prove.Cap16.RecMem
