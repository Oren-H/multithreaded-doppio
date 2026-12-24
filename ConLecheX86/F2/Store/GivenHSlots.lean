import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.F2.Store.Given

namespace ConLecheX86.F2.Store.Given

section Slots
variable [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
  {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)}

omit [XHost] in
/-- `c(%S)` for `c = 8192 + 4 i`: slot `i`. -/
theorem rd_hslot (c i : Nat) (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗ F) (hc : c = 8192 + 4 * i)
    (hi : i < hs.length) (hb : c < 2 ^ 32) :
    X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  have h2 := ConLecheX86.Prove.Store.MemRd.of_words32_in (ea := S + BitVec.ofNat 64 c) (off := 4 * i) h
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 4 * i / 4 = i by omega] at h2

/-- Slot `i` and its access check, before the next step. -/
theorem wpS_hslot (S : BitVec 64) (hs : List (BitVec 32)) (c i : Nat)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗ F) (hR : RdOK (S + 8192#64) (4 * hs.length))
    (hc : c = 8192 + 4 * i) (hi : i < hs.length) (hb : c < 2 ^ 32)
    (k : X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) → RdOK (S + BitVec.ofNat 64 c) 4 →
      X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) :=
  k (rd_hslot c i h hc hi hb)
    (RdOK.within hR (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
end Slots

end ConLecheX86.F2.Store.Given
