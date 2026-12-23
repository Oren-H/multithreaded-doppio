import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.Blocks

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.F1

/-- A word load at word `j` of a word list, at an address written as the rule computes it. -/
theorem rd_word {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (Satisfies Q) addr .W64 (ws.getD j 0#64) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, sepConj_assoc] at h
  exact MemRd.of_pts64 h

theorem addr_add (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

theorem sub_one_ofNat {n : Nat} (h : n < 2 ^ 64) (hn : n ≠ 0) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- At a give-up: the handed memory is any heap, the caller's frame `R` unchanged. -/
theorem end_mem {m : DataMem} {A B R : SepProp} (hm : m ⊨ A ∗ B ∗ R) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A leaf's return memory (reservation 0): the return cell and the contract's memory. -/
theorem ret_mem0 {Q : SepProp} {r v : BitVec 64} {m : DataMem} (h : m ⊨ (r ↦₆₄ v) ∗ Q) :
    m ⊨ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗ Q := by
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) h

theorem bne_zero_of {n : Nat} (h : n < 2 ^ 64) (hz : (BitVec.ofNat 64 n == 0#64) = false) : n ≠ 0 := by
  intro e; subst e; exact absurd hz (by decide)

theorem eq_zero_of {n : Nat} (h : n < 2 ^ 64) (hz : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact this

theorem word_eq_zero {w : BitVec 64} (h : w = 0#64) : w.toNat = 0 := by rw [h]; rfl

theorem word_ne_zero {w : BitVec 64} (h : (w == 0#64) = false) : w.toNat ≠ 0 := by
  intro e; apply absurd h; simp [BitVec.eq_of_toNat_eq (e.trans rfl : w.toNat = (0#64).toNat)]

variable [XHost]

abbrev GiveUp (a : Int64) : Prop := ConLecheX86.Prove.Exit.GiveUp a

abbrev GiveUpAt (t : MachineData) (a : Int64) (s : MachineData) : Prop := ConLecheX86.Prove.Exit.GiveUpAt t a s

end ConLecheX86.Prove.F1
