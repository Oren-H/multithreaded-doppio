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

/-- A bound in `Nat` for a child handle below its parent. -/
theorem sl_lt32 {a b : Nat} (h : a + 3 ≤ b) (hb : b < 2 ^ 32) : a < 2 ^ 32 := by omega

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.Dread.SlotsProof
