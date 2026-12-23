import ConLecheX86.Prove.F11.DreadSlotsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel
open ConLecheX86.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

/-- Owned bytes `[a, c)` cut at `b`. -/
theorem region_cut {a b : BitVec 64} {c : Nat} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c) (hc : c ≤ 2 ^ 64) :
    memRegion a (c - a.toNat) = memRegion a (b.toNat - a.toNat) ∗ memRegion b (c - b.toNat) := by
  have e := memRegion_split a (b.toNat - a.toNat) (c - b.toNat) (by omega)
  have e2 : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e2, show b.toNat - a.toNat + (c - b.toNat) = c - a.toNat by omega] at e
  exact e

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.Dread.SlotsProof
