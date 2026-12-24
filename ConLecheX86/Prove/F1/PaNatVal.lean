import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.GenMakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaNatVal

/-! ## The model -/

/-- con-leche's value of a run of decimal digits. -/
abbrev dv (ds : List UInt8) : Nat := ConLeche.Json.digitsValue ds

/-- A non-empty run of ASCII digits (bytes 48..57). -/
def DigitsOK (ds : List UInt8) : Prop := ds ≠ [] ∧ ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57

instance (ds : List UInt8) : Decidable (DigitsOK ds) := by unfold DigitsOK; infer_instance

theorem dv_snoc (A : List UInt8) (d : UInt8) : dv (A ++ [d]) = 10 * dv A + (d.toNat - 48) := by
  simp only [dv, ConLeche.Json.digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem foldl_lt (A : List UInt8) (h : ∀ d ∈ A, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (n : Nat) :
    A.foldl (fun n d => 10 * n + (d.toNat - 0x30)) n < (n + 1) * 10 ^ A.length := by
  induction A generalizing n with
  | nil => simp
  | cons d A ih =>
    have hd := h d (List.mem_cons_self ..)
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (10 * n + (d.toNat - 0x30))
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have h1 : (10 * n + (d.toNat - 0x30) + 1) * 10 ^ A.length ≤ (10 * (n + 1)) * 10 ^ A.length :=
      Nat.mul_le_mul_right _ (by lia)
    have h2 : (10 * (n + 1)) * 10 ^ A.length = (n + 1) * (10 ^ A.length * 10) := by
      rw [Nat.mul_comm 10 (n + 1), Nat.mul_assoc, Nat.mul_comm 10]
    lia

theorem dv_lt (A : List UInt8) (h : ∀ d ∈ A, 48 ≤ d.toNat ∧ d.toNat ≤ 57) : dv A < 10 ^ A.length := by
  have := foldl_lt A h 0
  simp only [Nat.zero_add, Nat.one_mul] at this
  exact this

def regs (ds : List UInt8) (t : MachineData) : Prop := t.regs.rdx.toBitVec.toNat = ds.length

/-- The digits as the bytes the code reads. -/
abbrev Bs (ds : List UInt8) : List (BitVec 8) := ds.map UInt8.toBitVec

variable [XHost]

/-- The caller's cells: the digit bytes at `rsi` and the word `S_LIT_RES`. -/
def buf (lr : BitVec 64) (ds : List UInt8) (t : MachineData) : SepProp :=
  (t.regs.rsi.toBitVec ↦ᵣ Bs ds) ∗ LitCell t.regs.r14.toBitVec lr

/-- The bytes are readable. -/
def bufAcc (ds : List UInt8) (t : MachineData) : Prop := RdOK t.regs.rsi.toBitVec ds.length

omit [XHost] in
/-- The byte test of the code (`subl $48`, `cmpl $9`, `ja`): not above 9 means an ASCII digit. -/
theorem digit_of_ult {v : BitVec 32} (hv : v.toNat < 256) (h : (9#32).ult (v - 48#32) = false) :
    48 ≤ v.toNat ∧ v.toNat ≤ 57 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- `rax ← 10 rax + (byte - 48)` (`imulq $10`, `addq`), with no wrap below `10^18`. -/
theorem acc_step {v : BitVec 32} {a : BitVec 64} (h48 : 48 ≤ v.toNat) (h57 : v.toNat ≤ 57) (ha : a.toNat < 10 ^ 18) :
    (BitVec.setWidth 64 (v - 48#32) + a * 10#64).toNat = 10 * a.toNat + (v.toNat - 48) := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem take_succ_digits {ds : List UInt8} {i : Nat} (hi : i < ds.length)
    (h : ∀ d ∈ ds.take i, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (hd : 48 ≤ ds[i].toNat ∧ ds[i].toNat ≤ 57) :
    ∀ d ∈ ds.take (i + 1), 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  intro d hd'
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h1 | h1
  · exact h d h1
  · rw [h1]; exact hd

omit [XHost] in
theorem dv_take_succ {ds : List UInt8} {i : Nat} (hi : i < ds.length) :
    dv (ds.take (i + 1)) = 10 * dv (ds.take i) + (ds[i].toNat - 48) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, dv_snoc]

omit [XHost] in
/-- The byte the code loads at `i`, as a 32-bit number: the digit text's byte. -/
theorem byte_at {ds : List UInt8} {i : Nat} (hi : i < ds.length) :
    (BitVec.setWidth 32 (wordOfBytes .W8 (((Bs ds).drop i).take 1))).toNat = ds[i].toNat := by
  rw [ConLecheX86.Prove.F1.byte32_toNat (by simpa using hi)]
  simp only [Bs, List.getElem_map]; rfl

/-- A load the proof states itself, given to the stepper as an assumption (the memory assertion as in the goal). -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

end ConLecheX86.Prove.F1.PaNatVal
