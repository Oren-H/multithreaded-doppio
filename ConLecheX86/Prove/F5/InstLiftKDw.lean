import ConLecheX86.Prove.F5.InstLiftK
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Compose.Bridge.MakerKFacts
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk ConLecheX86.Prove.View
open ConLecheX86.Prove.F11 (TierI IbList)
open ConLecheX86.Prove.F11.Tbl (ILA)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Compose.Bridge (withArea meets_area FreshFrom freshT dwT)
open ConLecheX86.Prove.F5.InstLift (valsOf rangeAt ilKind VsOK)

namespace ConLecheX86.Prove.F5.InstLiftK

def ilTd (V : KView) (st0 : Store) (tv0 : V.T.Img) : Tables := freshT (dwT (geomT V tv0)) st0

theorem ilTd_cells' (V : KView) (st0 : Store) (tv0 : V.T.Img) (S : BitVec 64) (vi : (ilTd V st0 tv0).Img) :
    (ilTd V st0 tv0).cells S vi = V.T.cells S vi := rfl

variable [XHost]

end ConLecheX86.Prove.F5.InstLiftK
