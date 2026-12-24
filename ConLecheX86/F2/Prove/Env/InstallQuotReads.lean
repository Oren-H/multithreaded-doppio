import X86WP.Loop.Tactic
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.F2.Prove.Env.InstallQuot

theorem re_rd_lo {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} (c i : Nat) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (he : (r + BitVec.ofNat 64 c - a).toNat = 8 * i) (hi : i < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) (r + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 (ws.getD i 0#64)) := by
  have e : r + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 := by
    rw [← he, BitVec.ofNat_toNat, BitVec.setWidth_eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := MemRd.of_words64_word (o := 0) (w := .W32) h (by decide) hi
  rw [← e] at this
  exact this

theorem re_rd_hi {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} (c i : Nat) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (he : (r + BitVec.ofNat 64 c - a).toNat = 8 * i + 4) (hi : i < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) (r + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 (ws.getD i 0#64 >>> 32)) := by
  have e : r + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4 := by
    have h2 : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * i + 4) := by
      rw [← he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← h2]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := MemRd.of_words64_word (o := 4) (w := .W32) h (by decide) hi
  rw [← e] at this
  exact this

end ConLecheX86.F2.Prove.Env.InstallQuot
