import ConLecheX86.F2.Prove.Nat.DivWords.Cuts
import ConLecheX86.Prove.Nat.DivmodSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod

/-! ## Addresses and lengths -/

/-- The cell `k` addressed from the end. -/
theorem idx_addr (x : DivArgs) (p : BitVec 64) (k : Nat) : endA x p + idx x k * 8#64 = p + BitVec.ofNat 64 k * 8#64 := by
  unfold endA idx
  rw [← ConLecheX86.WordArrays.ofNat_mul8]
  generalize BitVec.ofNat 64 x.b.length = N
  generalize BitVec.ofNat 64 k = K
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem idx_succ (x : DivArgs) (k : Nat) : idx x k + 1#64 = idx x (k + 1) := by
  unfold idx
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 x.b.length = N
  generalize BitVec.ofNat 64 k = K
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The index is 0 at the end alone. -/
theorem idx_zero (x : DivArgs) {k : Nat} (hk : k ≤ x.b.length) (hb : x.b.length < 2 ^ 53) : idx x k = 0#64 ↔ k = x.b.length := by
  unfold idx
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    lia
  · rintro rfl; exact BitVec.sub_self _

theorem low_length (x : DivArgs) (j : Nat) {Rl : List (BitVec 64)} (h : Rl.length = x.b.length) : (low x j Rl).length = x.b.length := by
  simp only [low, dvd, List.length_take, List.length_cons]; lia

theorem low_getD (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) {k : Nat} (h : k < x.b.length) : (low x j Rl).getD k 0#64 = (dvd x j Rl).getD k 0#64 := by
  simp only [low, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

variable [XHost]

/-- The cell `k` of `b` may be read. -/
theorem b_cell {x : DivArgs} (hF : Facts x) {k : Nat} (hk : k < x.b.length) : X86WP.RdOK (x.pb + BitVec.ofNat 64 k * 8#64) 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrb, -, -⟩ := hF
  rw [ConLecheX86.WordArrays.ofNat_mul8]; exact hrb.sub (8 * k) 8 (by lia)

/-- The cell `k` of the window may be read and written. -/
theorem w_cell {x : DivArgs} (hF : Facts x) {j k : Nat} (hj : j < x.mw) (hba : x.b.length ≤ x.a.length) (hk : k < x.b.length) :
    X86WP.WrOK (winA x j + BitVec.ofNat 64 k * 8#64) 8 := by
  obtain ⟨-, -, -, haq, -, -, -, -, -, -, -, hwq, -⟩ := hF
  unfold DivArgs.mw at hj
  rw [ConLecheX86.WordArrays.ofNat_mul8, winA, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hwq.sub (8 * j + 8 * k) 8 (by lia)

end ConLecheX86.F2.Prove.Nat.DivWords
