import ConLecheX86.F2.Compose.PinsF2MSupp

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Entries (SupportedIn)

namespace ConLecheX86.F2.Compose.PinsM.Keep

/-- `K` holds exactly the heap `k`, which carries no mapping token. -/
def ExactK (K : SepProp) (k : Heap) : Prop :=
  (∀ h, K.holds h ↔ h = k) ∧ ∀ x, k.mapped x = false

/-- No heap of `Q` has a cell where `k` has one. -/
def AvoidK (Q : SepProp) (k : Heap) : Prop :=
  ∀ h, Q.holds h → ∀ x, (k.phys x).isSome → h.phys x = none

/-- **A 64-bit points-to is exact**: it holds of its eight bytes' heap only. -/
theorem exact_pt64 (p v : BitVec 64) :
    ExactK (p ↦₆₄ v) (Heap.bytesK .rw p [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]) := by
  refine ⟨fun h => ?_, fun _ => rfl⟩
  rw [pointsTo64_eq, pointsToBytes_holds]
  exact ⟨fun hh => hh.2, fun hh => ⟨by simp, hh⟩⟩

/-- **Support in a smaller region is support in a larger one**. -/
theorem supportedIn_weaken {Q Q' : BitVec 64 → HeapCell → Prop} {P : SepProp} (hQ : ∀ x c, Q x c → Q' x c) :
    SupportedIn Q P ⊢ SupportedIn Q' P :=
  fun _ hh => ⟨hh.1, fun x c hc => hQ x c (hh.2.1 x c hc), hh.2.2⟩

/-- A part of `Q` beside the rest gives `Q`'s part with `anyHeap`. -/
theorem sep_any_left {A B K : SepProp} (h : A ⊢ K ∗ anyHeap) : A ∗ B ⊢ K ∗ anyHeap :=
  entails_trans (sepConj_mono_left h)
    (entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right (entails_anyHeap _)))

/-- The same with the word in the right part. -/
theorem sep_any_right {A B K : SepProp} (h : B ⊢ K ∗ anyHeap) : A ∗ B ⊢ K ∗ anyHeap :=
  entails_trans (Entails.of_eq (sepConj_comm A B)) (sep_any_left h)

end ConLecheX86.F2.Compose.PinsM.Keep
