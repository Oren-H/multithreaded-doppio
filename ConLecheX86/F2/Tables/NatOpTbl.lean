import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.Prove.F10.HoistPS

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.PinsC (natOpWords tblAddr NatOpTblCells)
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)
open ConLecheX86.F2.Prove.F9.RoChunks (lab_nil)
open ConLecheX86.Prove.F10.Hoist (u32Bytes)

namespace ConLecheX86.F2.Tables.NatOpTbl

theorem rodata_nat_op_tbl :
    ConLecheX86.Text.Version14.rodata[2871]? = some (.label "nat_op_tbl") := by
  decide +kernel

def tblLits : List (Nat × Int64) :=
  ((ConLecheX86.Text.Version14.rodata.drop 2872).take 180).filterMap litOf

/-- **Step 1**: the group's run is exactly those literals. -/
theorem tbl_run :
    (ConLecheX86.Text.Version14.rodata.drop 2872).take 180 = tblLits.map litDir := by
  decide +kernel

/-- **Step 2**: their bytes are the bytes of the table's 180 u32 words. -/
theorem tbl_bytes : tblLits.flatMap litBytes = u32Bytes natOpWords := by
  decide +kernel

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

/-- **The chunk `image_at_label` hands out at `nat_op_tbl` IS `NatOpTblCells`**, at
every addressing function: the bytes of the group's 180 `.long` directives at the label's address are the 180
read-only u32 cells the two functions read. This is the equality route B's chunk premise and the arms' lent
cells meet in. -/
theorem chunk_eq [X86WP.XHost] (addr : Nat → Int64) :
    ((Kraken.Labels.label! "nat_op_tbl").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version14.rodata.drop 2872).take 180) 2872) = NatOpTblCells := by
  rw [tbl_run, runBytes_lits, tbl_bytes, NatOpTblCells, words32RO_eq_u32Bytes]

end ConLecheX86.F2.Tables.NatOpTbl
