import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F9.PinsB.SlotRun

variable [XHost]

omit [XHost] in
/-- Slot `i` of the H area, read at its displacement `c`. -/
theorem rd_slotAt {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (i c : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 8192#64) hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i) (hb : c < 2 ^ 32) :
    X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  subst hc
  have := X86WP.Heap.MemRd.of_words32_in (P := P) (a := S + 8192#64) (vs := hs) (ea := S + BitVec.ofNat 64 (8192 + 4 * i))
    (off := 4 * i) h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 4 * i / 4 = i by omega] at this

/-- The read of slot `i` stated for the steps after it. -/
theorem wpS_slot {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (i c : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 8192#64) hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i) (hb : c < 2 ^ 32)
    (k : X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) → X86WP.wpS p Q E s (Satisfies P)) :
    X86WP.wpS p Q E s (Satisfies P) := k (rd_slotAt i c h hi hc hb)

/-- The same at an exit. -/
theorem exS_slot {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData}
    {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (i c : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 8192#64) hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i) (hb : c < 2 ^ 32)
    (k : X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) → X86WP.ExitS E a s (Satisfies P)) :
    X86WP.ExitS E a s (Satisfies P) := k (rd_slotAt i c h hi hc hb)

end ConLecheX86.F2.Prove.F9.PinsB.SlotRun
