import ConLecheX86Text.Version26
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Tables.NatOpTbl
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.F2.Tables.NatOpTblText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (Code CallArgs textImage)

namespace ConLecheX86.F2.Tables.NatOpCarve

variable [XHost]

/-- **The top carve**: at the real `.rodata` placed at `k1`, `nat_op_tbl`'s 180 read-only u32 cells are taken out
of `RO3` and `RO3` is handed back whole. -/
theorem natOpTbl_keep_c3 {code : Program} {k0 k1 : Nat} (a : CallArgs)
    (hro : Code ConLecheX86.Text.Version26.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version26.rodata k0 k1 a ⊢
      ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version26.rodata k0 k1 a := by
  have h := ConLecheX86.Compose.RoSplit.image_at_label (code := code) (k0 := k0) 180 hro
    ConLecheX86.F2.Prove.F9.RoChunks.rodata_data
    ConLecheX86.F2.Tables.NatOpTbl.rodata_nat_op_tbl
  have hk := ConLecheX86.Prove.F9.ClCheck.Fix.ro3_chunk_keep a _ _ (ROPlain.pointsToBytesRO _ _) h
  rw [show (2871 : Nat) + 1 = 2872 from rfl, ConLecheX86.F2.Tables.NatOpTbl.chunk_eq] at hk
  exact hk

end ConLecheX86.F2.Tables.NatOpCarve
