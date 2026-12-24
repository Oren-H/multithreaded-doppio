import ConLecheX86Text.Version29
import ConLecheX86.Isa.RoImage
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Tables.NatOpTbl
import ConLecheX86.F2.Tables.NatOpTblText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Prove.F9.PinsC (natOpWords tblAddr)
open ConLecheX86.Prove.F9.RoChunks (runBytes_lits)
open ConLecheX86.F2.Prove.F9.RoChunks (rodata_data)
open ConLecheX86.Prove.F10.Hoist (u32Bytes u32Bytes_length)

namespace ConLecheX86.F2.Tables.TblRd

open ConLecheX86.Text.Version29 (rodata)
open ConLecheX86.F2.Tables.NatOpTbl (rodata_nat_op_tbl tbl_run tbl_bytes)

/-- **The group's bytes are the table's words' bytes**, at every address map and every offset. -/
theorem tbl_runBytes [Kraken.Labels] (addr : Nat → Int64) (j : Nat) :
    runBytes addr ((rodata.drop 2872).take 180) j = u32Bytes natOpWords := by
  rw [tbl_run, runBytes_lits, tbl_bytes]

/-- A label contributes no byte to an image. -/
theorem dirImage_label [Kraken.Labels] (l : Kraken.Label) (x : Int64) :
    ConLecheX86.Check.dirImage (.label l) x = [] := rfl

theorem tbl_hsplit :
    rodata = rodata.take 2871 ++
      (Kraken.Directive.label "nat_op_tbl" :: (rodata.drop 2872).take 180) ++ rodata.drop 3052 :=
  (ConLecheX86.Compose.RoSplit.split_at_label 180 rodata_nat_op_tbl).1

/-- The length of the part before the label. -/
theorem tbl_pre_length : (rodata.take 2871).length = 2871 :=
  (ConLecheX86.Compose.RoSplit.split_at_label 180 rodata_nat_op_tbl).2

theorem tbl_rdOK [Host] {code : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}
    (hro : Code rodata k1) :
    @RdOK (xhostOf code rodata k0 k1 a t) (@tblAddr (xhostOf code rodata k0 k1 a t))
      (4 * natOpWords.length) := by
  have hlab : Kraken.Labels.label! "nat_op_tbl" = Host.addrOf (k1 + 2871) :=
    ConLecheX86.Compose.RoSplit.label_addr 180 hro rodata_nat_op_tbl
  have h := rdOK_run (code := code) (k0 := k0) (a := a) (t := t) hro rodata_data tbl_hsplit
    (n := 4 * natOpWords.length) (Nat.le_of_eq (by
      rw [tbl_pre_length, runBytes_cons, dirImage_label, List.nil_append, tbl_runBytes,
        u32Bytes_length]))
  rw [tbl_pre_length] at h
  show @RdOK (xhostOf code rodata k0 k1 a t) (Kraken.Labels.label! "nat_op_tbl").toBitVec _
  rw [hlab]
  exact h

end ConLecheX86.F2.Tables.TblRd
