import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.Prove.F10.HoistPS

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.PinsC (natOpWords tblAddr NatOpTblCells)
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)

open ConLecheX86.Prove.F10.Hoist (u32Bytes)

namespace ConLecheX86.F2.Tables.NatOpTbl

/-- **A read-only u32 cell list IS its read-only bytes** - the read-only twin of
`ConLecheX86.Prove.F10.Hoist.pointsToWords32_eq_u32Bytes`, which existed
only for the writable form. -/
theorem words32RO_eq_u32Bytes (a : BitVec 64) (vs : List (BitVec 32)) :
    (a ↦₃₂ᵣ* vs) = (a ↦ᵣ u32Bytes vs) := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons, ih, pointsTo32RO_eq_pointsToBytesRO]
    show _ = a ↦ᵣ (unpack32 v ++ u32Bytes vs)
    rw [pointsToBytesRO_append, unpack32_length]

end ConLecheX86.F2.Tables.NatOpTbl
