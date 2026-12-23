import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.F3bSpecs
import X86WP.Core
import AsmRead

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Mul

open ConLecheX86.Prove.Nat

/-- Setting word `p` of a list changes its value by the difference of the two words at place `p`. -/
theorem natOfWords_set (W : List (BitVec 64)) (p : Nat) (v : BitVec 64) (hp : p < W.length) :
    natOfWords (W.set p v) + 2 ^ (64 * p) * (W.getD p 0#64).toNat =
      natOfWords W + 2 ^ (64 * p) * v.toNat := by
  have hW : W = W.take p ++ W[p] :: W.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hS : W.set p v = W.take p ++ v :: W.drop (p + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr (fun h => absurd hp h)]
  have hg : W.getD p 0#64 = W[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hl : (W.take p).length = p := List.length_take_of_le (Nat.le_of_lt hp)
  rw [hS, hg]
  conv => rhs; rw [hW]
  rw [natOfWords_append, natOfWords_append, hl, natOfWords_cons, natOfWords_cons, Nat.mul_add, Nat.mul_add]
  omega

/-- The product of two words plus two words fits in two words: `(2^64-1)^2 + 2 (2^64-1) = 2^128 - 1`. -/
theorem mul_add_add_lt (x y c d : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hc : c < 2 ^ 64)
    (hd : d < 2 ^ 64) : x * y + c + d < 2 ^ 128 := by
  have h1 : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by decide
  rw [h2] at h1
  omega

/-- The product of two canonical non-empty numbers has at most one zero word on top:
`A * B ≥ 2^(64 (la + lb - 2))`. -/
theorem natOfWords_mul_ge (a b : List (BitVec 64)) (ha : Canonical a) (hb : Canonical b) (hane : a ≠ [])
    (hbne : b ≠ []) : 2 ^ (64 * (a.length + b.length - 2)) ≤ natOfWords a * natOfWords b := by
  have h1 := natOfWords_ge_of_canonical a ha hane
  have h2 := natOfWords_ge_of_canonical b hb hbne
  have hla : 1 ≤ a.length := List.length_pos_iff.mpr hane
  have hlb : 1 ≤ b.length := List.length_pos_iff.mpr hbne
  have e : 64 * (a.length + b.length - 2) = 64 * (a.length - 1) + 64 * (b.length - 1) := by omega
  rw [e, Nat.pow_add]
  exact Nat.mul_le_mul h1 h2

/-- The out word of a column: `k + b[j] * a[i] + w` (mod `2^64`). -/
theorem col_lo (bj ai k w : BitVec 64) :
    k + bj * ai + w = BitVec.ofNat 64 (bj.toNat * ai.toNat + k.toNat + w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The carry word of a column: the high word of the product and the two carries. -/
theorem col_hi (bj ai k w : BitVec 64) :
    BitVec.ofInt 64 ((bj.unsigned * ai.unsigned) >>> 64) +
        BitVec.ofNat 64 (decide (18446744073709551616 ≤ k.toNat + (bj * ai).toNat)).toNat +
      BitVec.ofNat 64 (decide (18446744073709551616 ≤ (k + bj * ai).toNat + w.toNat)).toNat =
    BitVec.ofNat 64 ((bj.toNat * ai.toNat + k.toNat + w.toNat) / 2 ^ 64) := by
  rw [X86WP.mul_hi_eq]
  have hx := bj.isLt; have hy := ai.isLt; have hk := k.isLt; have hw := w.isLt
  have hP : bj.toNat * ai.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by decide
  rw [h2] at hP
  have hm : (bj * ai).toNat = bj.toNat * ai.toNat % 2 ^ 64 := BitVec.toNat_mul bj ai
  have hka : (k + bj * ai).toNat = (k.toNat + bj.toNat * ai.toNat % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hm]
  rw [hm, hka]
  generalize bj.toNat * ai.toNat = P at *
  apply BitVec.eq_of_toNat_eq
  have hdm := Nat.div_add_mod P (2 ^ 64)
  by_cases c1 : 18446744073709551616 ≤ k.toNat + P % 2 ^ 64 <;>
  by_cases c2 : 18446744073709551616 ≤ (k.toNat + P % 2 ^ 64) % 2 ^ 64 + w.toNat <;>
  simp only [c1, c2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, BitVec.toNat_add,
    BitVec.toNat_ofNat] <;>
  omega

/-! ## The loops in Lean: what the code computes, word by word -/

def colStep (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) (k : BitVec 64)
    (j : Nat) : List (BitVec 64) × BitVec 64 :=
  let t := (b.getD j 0#64).toNat * ai.toNat + k.toNat + (W.getD (i + j) 0#64).toNat
  (W.set (i + j) (BitVec.ofNat 64 t), BitVec.ofNat 64 (t / 2 ^ 64))

def colLoop (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) :
    Nat → List (BitVec 64) × BitVec 64
  | 0 => (W, 0#64)
  | j + 1 => colStep ai b i (colLoop ai b i W j).1 (colLoop ai b i W j).2 j

/-- The out words after `i` rows: the cleared buffer, then per row the columns and the carry word at
place `i + lb`. -/
def rowLoop (a b : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => List.replicate (a.length + b.length) 0#64
  | i + 1 =>
    (colLoop (a.getD i 0#64) b i (rowLoop a b i) b.length).1.set (i + b.length)
      (colLoop (a.getD i 0#64) b i (rowLoop a b i) b.length).2

theorem colLoop_length (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) :
    ∀ j, (colLoop ai b i W j).1.length = W.length
  | 0 => by simp only [colLoop]
  | j + 1 => by
    simp only [colLoop, colStep, List.length_set]; exact colLoop_length ai b i W j

/-- The columns of a row leave the words at and past place `i + j` alone. -/
theorem colLoop_getD_of_ge (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) :
    ∀ j p, i + j ≤ p → (colLoop ai b i W j).1.getD p 0#64 = W.getD p 0#64
  | 0, _, _ => by simp only [colLoop]
  | j + 1, p, hp => by
    simp only [colLoop, colStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact colLoop_getD_of_ge ai b i W j p (by omega)

/-- The value of the columns: the words and the carry hold the row's start plus `ai * b[0, j)` at place `i`. -/
theorem colLoop_value (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) :
    ∀ j, i + j ≤ W.length →
      natOfWords (colLoop ai b i W j).1 + (colLoop ai b i W j).2.toNat * 2 ^ (64 * (i + j)) =
        natOfWords W + 2 ^ (64 * i) * (ai.toNat * natOfWords (b.take j))
  | 0, _ => by simp [colLoop]
  | j + 1, hj => by
    have ih := colLoop_value ai b i W j (by omega)
    have hlen := colLoop_length ai b i W j
    simp only [colLoop, colStep]
    generalize hC : (colLoop ai b i W j).1 = C at ih hlen
    generalize hk : (colLoop ai b i W j).2 = k at ih
    have hx := (b.getD j 0#64).isLt
    have hy := ai.isLt
    have hc := k.isLt
    have hd := (C.getD (i + j) 0#64).isLt
    generalize ht : (b.getD j 0#64).toNat * ai.toNat + k.toNat + (C.getD (i + j) 0#64).toNat = t
    have htlt : t < 2 ^ 128 := ht ▸ mul_add_add_lt _ _ _ _ hx hy hc hd
    have hset := natOfWords_set C (i + j) (BitVec.ofNat 64 t) (by omega)
    rw [BitVec.toNat_ofNat] at hset
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t / 2 ^ 64 < 2 ^ 64)]
    rw [natOfWords_take_succ]
    have hP : 2 ^ (64 * (i + (j + 1))) = 2 ^ (64 * (i + j)) * 2 ^ 64 := by
      rw [show 64 * (i + (j + 1)) = 64 * (i + j) + 64 by omega, Nat.pow_add]
    have hQ : 2 ^ (64 * (i + j)) = 2 ^ (64 * i) * 2 ^ (64 * j) := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [hP]
    have hdm := Nat.div_add_mod t (2 ^ 64)
    generalize 2 ^ (64 * (i + j)) = P at *
    generalize 2 ^ (64 * i) = Pi at *
    generalize 2 ^ (64 * j) = Pj at *
    generalize natOfWords (List.take j b) = Bj at *
    generalize (b.getD j 0#64).toNat = bj at *
    generalize ai.toNat = a' at *
    generalize (C.getD (i + j) 0#64).toNat = w at *
    generalize k.toNat = kk at *
    subst hQ
    have e1 : t / 2 ^ 64 * (Pi * Pj * 2 ^ 64) = Pi * Pj * (2 ^ 64 * (t / 2 ^ 64)) := by
      generalize t / 2 ^ 64 = q
      generalize (2 : Nat) ^ 64 = T
      ac_rfl
    have e2 : Pi * Pj * (t % 2 ^ 64) + Pi * Pj * (2 ^ 64 * (t / 2 ^ 64)) = Pi * Pj * t := by
      rw [← Nat.mul_add, Nat.add_comm, hdm]
    have e3 : Pi * Pj * t = Pi * Pj * (bj * a') + Pi * Pj * kk + Pi * Pj * w := by
      rw [← ht, Nat.mul_add, Nat.mul_add]
    have e4 : Pi * (a' * (Bj + Pj * bj)) = Pi * (a' * Bj) + Pi * Pj * (bj * a') := by
      rw [Nat.mul_add a', Nat.mul_add Pi]
      ac_rfl
    have e5 : kk * (Pi * Pj) = Pi * Pj * kk := Nat.mul_comm _ _
    rw [e1, e4]
    omega

theorem rowLoop_length (a b : List (BitVec 64)) : ∀ i, (rowLoop a b i).length = a.length + b.length
  | 0 => by simp [rowLoop]
  | i + 1 => by
    simp only [rowLoop, List.length_set, colLoop_length]; exact rowLoop_length a b i

/-- The words at and past place `i + lb` are still zero after `i` rows. -/
theorem rowLoop_zero (a b : List (BitVec 64)) : ∀ i p, i + b.length ≤ p → (rowLoop a b i).getD p 0#64 = 0#64
  | 0, p, _ => by
    simp only [rowLoop, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | i + 1, p, hp => by
    simp only [rowLoop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      colLoop_getD_of_ge _ _ _ _ _ _ (by omega)]
    exact rowLoop_zero a b i p (by omega)

/-- The value of the rows: after `i` rows the words hold `a[0, i) * b`. -/
theorem rowLoop_value (a b : List (BitVec 64)) : ∀ i, i ≤ a.length →
    natOfWords (rowLoop a b i) = natOfWords (a.take i) * natOfWords b
  | 0, _ => by
    simp only [rowLoop, List.take_zero, natOfWords_nil, Nat.zero_mul]
    generalize a.length + b.length = n
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]
  | i + 1, hi => by
    have ih := rowLoop_value a b i (by omega)
    have hlen := rowLoop_length a b i
    simp only [rowLoop]
    have hcl := colLoop_length (a.getD i 0#64) b i (rowLoop a b i) b.length
    have hcv := colLoop_value (a.getD i 0#64) b i (rowLoop a b i) b.length (by omega)
    have h0 := colLoop_getD_of_ge (a.getD i 0#64) b i (rowLoop a b i) b.length (i + b.length) (Nat.le_refl _)
    rw [rowLoop_zero a b i (i + b.length) (Nat.le_refl _)] at h0
    generalize (colLoop (a.getD i 0#64) b i (rowLoop a b i) b.length) = C at hcl hcv h0 ⊢
    have hset := natOfWords_set C.1 (i + b.length) C.2 (by omega)
    rw [h0] at hset
    simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hset
    rw [List.take_of_length_le (Nat.le_refl _)] at hcv
    rw [natOfWords_take_succ, ih] at *
    rw [hset, Nat.mul_comm (2 ^ (64 * (i + b.length))), hcv, Nat.add_mul]
    ac_rfl

/-! ## Word arrays: a cell at an address the code computes -/

/-- An owned word array around cell `i + j`, the cell at `q + j * 8` where `q = p + 8 i`. -/
theorem words_cell (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat)
    (hq : q = p + BitVec.ofNat 64 (8 * i)) (hj : i + j.toNat < ws.length) :
    (p ↦₆₄* ws) =
      (p ↦₆₄* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ ws.getD (i + j.toNat) 0#64) ∗
        ((q + j * 8#64 + 8#64) ↦₆₄* ws.drop (i + j.toNat + 1)) := by
  have e : p + BitVec.ofNat 64 (i + j.toNat) * 8#64 = q + j * 8#64 := by
    subst hq
    rw [ConLecheX86.WordArrays.ofNat_mul8, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  rw [ConLecheX86.WordArrays.words_split p ws (i + j.toNat) hj, e]

/-- After a store of `v` into that cell: the split form folds back to `ws.set (i + j) v`. -/
theorem words_cell_set (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat)
    (hq : q = p + BitVec.ofNat 64 (8 * i)) (hj : i + j.toNat < ws.length) (v : BitVec 64) :
    (p ↦₆₄* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ v) ∗
        ((q + j * 8#64 + 8#64) ↦₆₄* ws.drop (i + j.toNat + 1)) =
      (p ↦₆₄* ws.set (i + j.toNat) v) := by
  have hj' : i + j.toNat < (ws.set (i + j.toNat) v).length := by rw [List.length_set]; exact hj
  rw [words_cell p q j (ws.set (i + j.toNat) v) i hq hj', List.take_set_of_le (Nat.le_refl _),
    List.drop_set_of_lt (Nat.lt_succ_self _), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    Option.getD_some, List.getElem_set_self]

/-- A read-only word array around cell `i`, the cell at `q = p + 8 i`. -/
theorem wordsRO_cell0 (p q : BitVec 64) (ws : List (BitVec 64)) (i : Nat)
    (hq : q = p + BitVec.ofNat 64 (8 * i)) (hi : i < ws.length) :
    (p ↦₆₄ᵣ* ws) =
      (p ↦₆₄ᵣ* ws.take i) ∗ (q ↦₆₄ᵣ ws.getD i 0#64) ∗ ((q + 8#64) ↦₆₄ᵣ* ws.drop (i + 1)) := by
  have e : p + BitVec.ofNat 64 i * 8#64 = q := by
    rw [hq, ConLecheX86.WordArrays.ofNat_mul8]
  rw [ConLecheX86.WordArrays.wordsRO_split p ws i hi, e]

theorem getD_append_left (W T : List (BitVec 64)) {p : Nat} (h : p < W.length) :
    (W ++ T).getD p 0#64 = W.getD p 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

/-! ## The cleared prefix of the out buffer -/

theorem rep_take (c d : Nat) (X : List (BitVec 64)) (h : c ≤ d) :
    (List.replicate d 0#64 ++ X).take c = List.replicate c 0#64 := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_replicate, Nat.min_eq_left h]

theorem rep_getD (c d : Nat) (X : List (BitVec 64)) (h : c < d) :
    (List.replicate d 0#64 ++ X).getD c 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
  simp [h]

theorem rep_drop_succ (c : Nat) (o : List (BitVec 64)) :
    (List.replicate (c + 1) 0#64 ++ o.drop (c + 1)).drop (c + 1) = o.drop (c + 1) :=
  List.drop_left' (by simp)

theorem rep_drop (c : Nat) (o : List (BitVec 64)) :
    (List.replicate c 0#64 ++ o.drop c).drop (c + 1) = o.drop (c + 1) := by
  rw [List.drop_append]; simp [List.drop_drop]

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem addr_of_eq [Kraken.Labels] {regs : Reg64s} {a : AddrExpr} {ea ea' : BitVec 64}
    (h : X86WP.AddrEq regs a ea) (e : ea = ea') : X86WP.AddrEq regs a ea' := e ▸ h

/-! ## The cut table -/

abbrev outW (x : MulArgs) (i j : Nat) : List (BitVec 64) :=
  (colLoop (x.a.getD i 0#64) x.b i (rowLoop x.a x.b i) j).1

abbrev carry (x : MulArgs) (i j : Nat) : BitVec 64 :=
  (colLoop (x.a.getD i 0#64) x.b i (rowLoop x.a x.b i) j).2

theorem outW_succ (x : MulArgs) (i j : Nat) :
    outW x i (j + 1) = (outW x i j).set (i + j) (BitVec.ofNat 64 ((x.b.getD j 0#64).toNat *
      (x.a.getD i 0#64).toNat + (carry x i j).toNat + ((outW x i j).getD (i + j) 0#64).toNat)) := by
  simp only [outW, carry, colLoop, colStep]

theorem carry_succ (x : MulArgs) (i j : Nat) :
    carry x i (j + 1) = BitVec.ofNat 64 (((x.b.getD j 0#64).toNat * (x.a.getD i 0#64).toNat +
      (carry x i j).toNat + ((outW x i j).getD (i + j) 0#64).toNat) / 2 ^ 64) := by
  simp only [outW, carry, colLoop, colStep]

variable [XHost]

/-- What holds at the clear loop's head, besides the counter. -/
def ClearRegs (x : MulArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
  s.regs.r9.toBitVec = x.pb ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
  s.regs.r8.toBitVec = x.po ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (x.a.length + x.b.length) ∧
  0 < x.a.length ∧ 0 < x.b.length ∧ (x.a.length + x.b.length) ≤ x.o.length ∧
  x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53

def ColRegs (x : MulArgs) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
  Kept t s ∧ i < x.a.length ∧ 0 < x.b.length ∧
  s.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (8 * i) ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 (x.a.length - i) ∧
  s.regs.r8.toBitVec = x.po + BitVec.ofNat 64 (8 * i) ∧
  s.regs.r9.toBitVec = x.pb ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
  s.regs.r10.toBitVec.toNat ≤ x.b.length ∧
  s.regs.r11.toBitVec = carry x i s.regs.r10.toBitVec.toNat ∧
  (x.a.length + x.b.length) ≤ x.o.length ∧ x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53

/-- The access facts at the clear loop: the buffers at the registers that hold them, and the stack
(the reservation and the return cell, `StackAt 8` at the entry's `rsp`). -/
def ClearAcc (x : MulArgs) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.RdOK s.regs.r9.toBitVec (8 * x.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ StackAt 8 s.regs.rsp.toBitVec

def ColAcc (x : MulArgs) (i : Nat) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.a.length - i)) ∧ X86WP.RdOK s.regs.r9.toBitVec (8 * x.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * (x.o.length - i)) ∧ X86WP.RdOK s.regs.rsp.toBitVec 16

/-! ## The results -/

omit [XHost] in
theorem rowLoop_top (a b : List (BitVec 64)) (i : Nat) (hi : i < a.length) :
    (rowLoop a b (i + 1)).getD (i + b.length) 0#64 =
      (colLoop (a.getD i 0#64) b i (rowLoop a b i) b.length).2 := by
  have hl : i + b.length < (colLoop (a.getD i 0#64) b i (rowLoop a b i) b.length).1.length := by
    rw [colLoop_length, rowLoop_length]; omega
  simp only [rowLoop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hl, Option.getD_some]

omit [XHost] in
theorem result_top (x : MulArgs) (hfit : x.a.length + x.b.length ≤ x.o.length)
    (hn : x.a.length + x.b.length < 2 ^ 64) (hpos : 0 < x.a.length + x.b.length)
    (htop : (rowLoop x.a x.b x.a.length).getD (x.a.length + x.b.length - 1) 0#64 ≠ 0#64) :
    MulResult x (BitVec.ofNat 64 (x.a.length + x.b.length))
      (rowLoop x.a x.b x.a.length ++ x.o.drop (x.a.length + x.b.length)) := by
  have hl := rowLoop_length x.a x.b x.a.length
  have hv := rowLoop_value x.a x.b x.a.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hv
  have hr : (BitVec.ofNat 64 (x.a.length + x.b.length)).toNat = x.a.length + x.b.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  refine ⟨by rw [List.length_append, List.length_drop, hl]; omega, ?_⟩
  rw [ite_eq_right_iff.mpr (fun h' => absurd hfit (Nat.not_le.mpr h')), hr]
  refine ⟨Nat.le_refl _, ?_, List.drop_left' hl, fun _ _ => ?_⟩
  · rw [List.take_left' hl, hv]
  · rw [List.take_left' hl]
    apply canonical_of_ge
    refine Or.inr ?_
    have hs := natOfWords_take_succ (rowLoop x.a x.b x.a.length) (x.a.length + x.b.length - 1)
    rw [show x.a.length + x.b.length - 1 + 1 = x.a.length + x.b.length by omega,
      List.take_of_length_le (by omega)] at hs
    have h1 : 1 ≤ ((rowLoop x.a x.b x.a.length).getD (x.a.length + x.b.length - 1) 0#64).toNat := by
      rcases Nat.eq_zero_or_pos ((rowLoop x.a x.b x.a.length).getD (x.a.length + x.b.length - 1) 0#64).toNat
        with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) htop
      · exact h
    rw [hl, hs]
    have := Nat.mul_le_mul_left (2 ^ (64 * (x.a.length + x.b.length - 1))) h1
    rw [Nat.mul_one] at this
    omega

omit [XHost] in
theorem result_dec (x : MulArgs) (hfit : x.a.length + x.b.length ≤ x.o.length)
    (hn : x.a.length + x.b.length < 2 ^ 64) (ha0 : 0 < x.a.length) (hb0 : 0 < x.b.length)
    (htop : (rowLoop x.a x.b x.a.length).getD (x.a.length + x.b.length - 1) 0#64 = 0#64) :
    MulResult x (BitVec.ofNat 64 (x.a.length + x.b.length) - 1#64)
      (rowLoop x.a x.b x.a.length ++ x.o.drop (x.a.length + x.b.length)) := by
  have hl := rowLoop_length x.a x.b x.a.length
  have hv := rowLoop_value x.a x.b x.a.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hv
  have hr : (BitVec.ofNat 64 (x.a.length + x.b.length) - 1#64).toNat = x.a.length + x.b.length - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hs := natOfWords_take_succ (rowLoop x.a x.b x.a.length) (x.a.length + x.b.length - 1)
  rw [show x.a.length + x.b.length - 1 + 1 = x.a.length + x.b.length by omega,
    List.take_of_length_le (by omega), htop] at hs
  simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hs
  have ht : (rowLoop x.a x.b x.a.length ++ x.o.drop (x.a.length + x.b.length)).take
      (x.a.length + x.b.length - 1) = (rowLoop x.a x.b x.a.length).take (x.a.length + x.b.length - 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨by rw [List.length_append, List.length_drop, hl]; omega, ?_⟩
  rw [ite_eq_right_iff.mpr (fun h' => absurd hfit (Nat.not_le.mpr h')), hr]
  refine ⟨by omega, ?_, List.drop_left' hl, fun hca hcb => ?_⟩
  · rw [ht, ← hs, hv]
  · rw [ht]
    apply canonical_of_ge
    refine Or.inr ?_
    have hane : x.a ≠ [] := fun h => by rw [h] at ha0; simp at ha0
    have hbne : x.b ≠ [] := fun h => by rw [h] at hb0; simp at hb0
    have hge := natOfWords_mul_ge x.a x.b hca hcb hane hbne
    rw [List.length_take, hl, ← hs, hv, Nat.min_eq_left (by omega),
      show x.a.length + x.b.length - 1 - 1 = x.a.length + x.b.length - 2 by omega]
    exact hge

omit [XHost] in
theorem result_nofit (x : MulArgs) (h : x.o.length < x.a.length + x.b.length) : MulResult x NOFIT x.o :=
  ⟨rfl, by rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]; exact ⟨rfl, rfl⟩⟩

omit [XHost] in
theorem result_zero (x : MulArgs) (hfit : ¬x.o.length < x.a.length + x.b.length)
    (h0 : x.a.length = 0 ∨ x.b.length = 0) : MulResult x 0#64 x.o := by
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hfit)]
  refine ⟨by simp, ?_, rfl, fun _ _ => Or.inl (by simp)⟩
  simp only [BitVec.toNat_zero, List.take_zero, natOfWords_nil]
  rcases h0 with h | h
  · rw [List.eq_nil_of_length_eq_zero h]; simp
  · rw [List.eq_nil_of_length_eq_zero h]; simp

/-- A return of `nat_mul`: what the contract's outcome asks, from the result relation and the memory. -/
theorem mul_ret {x : MulArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : MulResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natMulC.Outcome 8 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natMulC_eq]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

end ConLecheX86.Prove.Nat.Mul
