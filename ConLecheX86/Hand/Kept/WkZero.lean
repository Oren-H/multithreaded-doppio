import ConLecheX86.Hand.Prove.F0.WkLayout
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Hand.Kept.WkZero

@[irreducible] def WKA_WORDS : Nat := ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES / 8

theorem WKA_WORDS_eq : WKA_WORDS = ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES / 8 := by unfold WKA_WORDS; rfl

@[irreducible] def WKN_WORDS : Nat := ConLecheX86.Hand.Prove.F0.WkLayout.C_WKN_BYTES / 8

theorem WKN_WORDS_eq : WKN_WORDS = ConLecheX86.Hand.Prove.F0.WkLayout.C_WKN_BYTES / 8 := by unfold WKN_WORDS; rfl

@[irreducible] def WK_WORDS : Nat := ConLecheX86.Hand.Prove.F0.WkLayout.C_WK_BYTES / 8

theorem WK_WORDS_eq : WK_WORDS = ConLecheX86.Hand.Prove.F0.WkLayout.C_WK_BYTES / 8 := by unfold WK_WORDS; rfl

theorem wka_bytes : ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES = 8 * WKA_WORDS := by rw [WKA_WORDS_eq]; decide

def WkRow (S : BitVec 64) : SepProp := (S + 7113543680#64) ↦₆₄* List.replicate WKA_WORDS 0#64

def WkFirst (S : BitVec 64) : SepProp := (S + 58265728#64) ↦₆₄* List.replicate 32768 0#64

def WkZ (S : BitVec 64) : SepProp := WkRow S ∗ WkFirst S

theorem wkRow_split (S : BitVec 64) :
    WkRow S = ((S + 7113543680#64) ↦₆₄* List.replicate 64768 0#64) ∗ ((S + 7114061824#64) ↦₆₄* List.replicate WKN_WORDS 0#64) ∗
      ((S + 7248803840#64) ↦₆₄* List.replicate 256 0#64) ∗ ((S + 7248805888#64) ↦₆₄* List.replicate WK_WORDS 0#64) := by
  unfold WkRow
  have e : WKA_WORDS = 64768 + (WKN_WORDS + (256 + WK_WORDS)) := by rw [WKA_WORDS_eq, WKN_WORDS_eq, WK_WORDS_eq]; decide
  have a1 : S + 7113543680#64 + BitVec.ofNat 64 (8 * 64768) = S + 7114061824#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : S + 7114061824#64 + BitVec.ofNat 64 (8 * WKN_WORDS) = S + 7248803840#64 := by rw [WKN_WORDS_eq, BitVec.add_assoc]; rfl
  have a3 : S + 7248803840#64 + BitVec.ofNat 64 (8 * 256) = S + 7248805888#64 := by rw [BitVec.add_assoc]; rfl
  rw [e, ← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append, List.length_replicate, a1, ← List.replicate_append_replicate,
    ConLecheX86.WordArrays.pointsToWords64_append, List.length_replicate, a2, ← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append, List.length_replicate, a3]

end ConLecheX86.Hand.Kept.WkZero
