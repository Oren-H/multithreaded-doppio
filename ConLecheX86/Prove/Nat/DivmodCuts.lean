import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Pilot.NatAdd
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86.Prove.Nat.F3bSpecs
import ConLecheX86.Prove.Nat.DivmodMath
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

/-! ## Facts of the arguments -/

/-- The pure facts the contract's arguments give, and the access facts of the four buffers. -/
def Facts [XHost] (x : DivArgs) : Prop :=
  x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ 1 ≤ x.b.length ∧
    x.a.length ≤ x.q.length ∧ x.b.length + 1 ≤ x.r.length ∧ x.q.length < 2 ^ 53 ∧ x.r.length < 2 ^ 53 ∧
    Canonical x.a ∧ Canonical x.b ∧
    X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.pq (8 * x.q.length) ∧ X86WP.WrOK x.pr (8 * x.r.length)

/-- `A`, `B`: the two numbers. -/
abbrev _root_.ConLecheX86.Prove.Nat.DivArgs.A (x : DivArgs) : Nat := natOfWords x.a
abbrev _root_.ConLecheX86.Prove.Nat.DivArgs.B (x : DivArgs) : Nat := natOfWords x.b

/-- The words of `a` that path L's bit loop walks: `la - lb + 1`. -/
def _root_.ConLecheX86.Prove.Nat.DivArgs.mw (x : DivArgs) : Nat := x.a.length - x.b.length + 1

/-! ## The cut table -/

variable [XHost]

/-! ## The return -/

/-! ## The regions -/

omit [XHost] in
theorem ult_true {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem ult_false {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

omit [XHost] in
/-- A read-only word array, its first word split off, in the normaliser's form. -/
theorem wordsRO_split0 (a : BitVec 64) (l : List (BitVec 64)) (h : 0 < l.length) :
    (a ↦₆₄ᵣ* l) = (a ↦₆₄ᵣ* l.take 0) ∗ (a ↦₆₄ᵣ l.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄ᵣ* l.drop 1) := by
  have := ConLecheX86.WordArrays.wordsRO_split a l 0 h
  rw [this]; congr 2 <;> simp

theorem natDivC_pre (x : DivArgs) (t : MachineData) :
    natDivC.pre x t = ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* x.q) ∗ (x.pr ↦₆₄* x.r)) := rfl

theorem result_small (x : DivArgs) (hF : Facts x) (hlt : x.a.length < x.b.length) :
    DivResult x 0#64 (BitVec.ofNat 64 x.a.length) x.q (x.a ++ x.r.drop x.a.length) := by
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, _⟩ := hF
  have hAB : x.A < x.B := natOfWords_lt_of_length_lt x.a x.b hcb hlt
  have hla : (BitVec.ofNat 64 x.a.length).toNat = x.a.length := toNat_ofNat_lt (by omega)
  have htk : (x.a ++ x.r.drop x.a.length).take x.a.length = x.a := List.take_left' rfl
  refine ⟨rfl, ?_, by simp, by rw [hla]; omega, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [List.length_append, List.length_drop]; omega
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, natOfWords_nil]
    exact (Nat.div_eq_of_lt hAB).symm
  · rw [hla, htk]; exact (Nat.mod_eq_of_lt hAB).symm
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero]; exact Or.inl rfl
  · rw [hla, htk]; exact hca
  · rw [List.drop_append, List.drop_of_length_le (by omega : x.a.length ≤ x.b.length + 1), List.nil_append,
      List.drop_drop]
    congr 1; omega

omit [XHost] in
theorem take_succ_getD (l : List (BitVec 64)) {n : Nat} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0#64] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

omit [XHost] in
theorem mid_take (P S : List (BitVec 64)) (u : BitVec 64) : (P ++ u :: S).take P.length = P :=
  List.take_left' rfl

omit [XHost] in
theorem mid_getD (P S : List (BitVec 64)) (u : BitVec 64) : (P ++ u :: S).getD P.length 0#64 = u := by
  simp [List.getD_eq_getElem?_getD]

omit [XHost] in
theorem mid_drop (P S : List (BitVec 64)) (u : BitVec 64) : (P ++ u :: S).drop (P.length + 1) = S := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]; rfl

omit [XHost] in
theorem mid_take' (P S : List (BitVec 64)) (u : BitVec 64) {n : Nat} (h : P.length = n) :
    (P ++ u :: S).take n = P := by subst h; exact mid_take P S u

omit [XHost] in
theorem mid_getD' (P S : List (BitVec 64)) (u : BitVec 64) {n : Nat} (h : P.length = n) :
    (P ++ u :: S).getD n 0#64 = u := by subst h; exact mid_getD P S u

omit [XHost] in
theorem mid_drop' (P S : List (BitVec 64)) (u : BitVec 64) {n : Nat} (h : P.length = n) :
    (P ++ u :: S).drop (n + 1) = S := by subst h; exact mid_drop P S u

omit [XHost] in
theorem B_one (x : DivArgs) (h : x.b.length = 1) : x.B = (x.b.getD 0 0#64).toNat := by
  match hb : x.b, h with
  | [w], _ => simp [DivArgs.B, hb]

omit [XHost] in
/-- `negq; sbbq; negq` on the remainder word: `1` when it is not zero, else `0`. -/
theorem neg_sbb_neg (r : BitVec 64) :
    -(-r - -r - BitVec.ofNat 64 (r != 0#64).toNat) = BitVec.ofNat 64 (r != 0#64).toNat := by
  rw [BitVec.sub_self, BitVec.zero_sub, BitVec.neg_neg]

omit [XHost] in
/-- The remainder of path W as a list: the word, cut to its length (`0` or `1`). -/
theorem rem_word (r : BitVec 64) (rt : List (BitVec 64)) :
    (BitVec.ofNat 64 (r != 0#64).toNat).toNat ≤ 1 ∧
    natOfWords ((r :: rt).take (BitVec.ofNat 64 (r != 0#64).toNat).toNat) = r.toNat ∧
    Canonical ((r :: rt).take (BitVec.ofNat 64 (r != 0#64).toNat).toNat) := by
  by_cases h : r = 0#64
  · subst h; simp [Canonical]
  · have e : (r != 0#64) = true := by simpa using h
    rw [e]; simp [Canonical, h]

end ConLecheX86.Prove.Nat.Divmod
