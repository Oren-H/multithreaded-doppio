import ConLecheX86.F2.Compose.SketchB2
import ConLecheX86.F2.Tables.NatOpCarve
import ConLecheX86.F2.Tables.TblRd
import ConLecheX86Text.Checker5
import ConLecheX86.F2.Compose.SketchBText

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)

namespace ConLecheX86.F2.Compose.B

theorem htbl_f2 [XHost] [HostOf C R] (k0 k1 : Nat) (_hc : Code C k0) (hr : Code R k1) (a : CallArgs) :
    ConLecheX86.Prove.F9.ClCheck.RO3 C R k0 k1 a ⊢
      ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ ConLecheX86.Prove.F9.ClCheck.RO3 C R k0 k1 a := by
  exact ConLecheX86.F2.Tables.NatOpCarve.natOpTbl_keep_c3 a hr

theorem htrd_f2 [X : XHost] [hH : HostOf C R] :
    RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length) := by
  obtain ⟨h, j0, j1, b, t, _, hro, _, e⟩ := hH.out
  subst e
  exact @ConLecheX86.F2.Tables.TblRd.tbl_rdOK h C j0 j1 b t hro

end ConLecheX86.F2.Compose.B
