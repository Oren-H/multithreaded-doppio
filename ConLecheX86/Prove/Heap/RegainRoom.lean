import ConLecheX86.Prove.Heap.Regain
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.Prove.F11.RoomLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.Lend SepProp

namespace X86WP.Heap

/-- **A room inside a bigger room.** The inner region's addresses are among the outer one's. -/
theorem ROInside.mono_region {b1 b2 : BitVec 64} {l1 l2 : Nat} {Q : SepProp}
    (hsub : ∀ a, InRegion b1 l1 a → InRegion b2 l2 a) (h : ROInside b1 l1 Q) : ROInside b2 l2 Q :=
  fun hh hq a b hc => hsub a (h hh hq a b hc)

/-- **A room's own bytes keep their read-only cells inside the room.** -/
theorem ROInside.roomBytes (base : BitVec 64) (len : Nat) :
    ROInside base len (RoomBytes base len) := by
  rintro h ⟨g, hg⟩ a b hc
  rw [holds_exactly.mp hg, roomHeap_phys] at hc
  by_cases hin : InRegion base len a
  · exact hin
  · rw [if_neg hin] at hc
    exact absurd hc (by simp)

end X86WP.Heap

namespace ConLecheX86.Prove.Heap

theorem roInside_roomQV {V : BitVec 64 → BitVec 64 → SepProp}
    (hV : ∀ r1 r2, SepProp.NoRO (V r1 r2)) {rt rt' rl : BitVec 64}
    (hrt : rt.toNat ≤ rt'.toNat) (hrl : rt'.toNat ≤ rl.toNat) :
    ROInside rt (rl.toNat - rt.toNat)
      (∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
        ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
          (RoomBytes rt (r1.toNat - rt.toNat) ∗ V r1 r2 ∗
            RoomBytes r2 (rt'.toNat - r2.toNat))) := by
  refine ROInside.sepExists fun r1 => ROInside.sepExists fun r2 => ROInside.pure_sepConj fun hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  have hlt := rl.isLt
  refine ROInside.sepConj ?_ (ROInside.sepConj (ROInside.of_noRO (hV r1 r2)) ?_)
  · exact ROInside.mono_region (inRegion_of_sub (by omega) (by omega) (by omega))
      (ROInside.roomBytes rt (r1.toNat - rt.toNat))
  · exact ROInside.mono_region (inRegion_of_sub (by omega) (by omega) (by omega))
      (ROInside.roomBytes r2 (rt'.toNat - r2.toNat))

end ConLecheX86.Prove.Heap
