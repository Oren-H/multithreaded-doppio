import ConLecheX86.Prove.Lvl.LeqFacts
import ConLecheX86Text.Lvl1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.Lvl.LeqSplit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.LeqModel

namespace ConLecheX86.Prove.Lvl.Leq

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
theorem tagIs16 {v : NodeL} (h : BitVec.ofNat 8 (tagOf (.l v)) = 16#8) : v = .zero := by
  cases v <;> simp only [tagOf] at h <;> first | rfl | exact absurd h (by decide)

omit [XHost] in
theorem tagNot16 {v : NodeL} (h : (BitVec.ofNat 8 (tagOf (.l v)) == 16#8) = false) : v ≠ .zero := by
  rintro rfl; exact absurd h (by decide)

omit [XHost] in
theorem r13_zero {w : BitVec 64} (h32 : w.toNat < 2 ^ 32) (h : BitVec.setWidth 32 w = 0#32) : w.toNat = 0 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem r13_dec {w : BitVec 64} (h32 : w.toNat < 2 ^ 32) (hne : (BitVec.setWidth 32 w == 0#32) = false) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w - 1#32)).toNat + 1 = w.toNat := by
  have hne' : BitVec.setWidth 32 w ≠ 0#32 := by simpa using hne
  have h1 : (BitVec.setWidth 32 w).toNat = w.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  have h0 : w.toNat ≠ 0 := fun h => hne' (BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl))
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [BitVec.toNat_setWidth] at h1
  omega

omit [XHost] in
theorem ztoNat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = w.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; omega

/-! ## The regions -/

end ConLecheX86.Prove.Lvl.Leq
