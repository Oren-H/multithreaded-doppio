import ConLecheX86.F2.Compose.Supply.PartOuterRetopAt
import ConLecheX86.F2.Compose.Supply.TwinModelAt

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt pinsCells_retopC16 frontCells_any)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)

namespace ConLecheX86.F2.Compose.Supply.PartOuterRetopAt

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The views a call is read at, with its type written out. -/
noncomputable abbrev vAt (a : CallArgs) : ConLecheX86.F2.Compose.Views :=
  viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size

/-- **`OuterRetopAt` at a call, at the twin's front**: the map, the views' model parameters (limits
`(mapAtOf a).M.lim2 a.b.size`), and the twin's entry state `initOf (mapAtOf a).M`. -/
theorem outerRetopAt_call (a : CallArgs) :
    OuterRetopAt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (vAt a).rd (vAt a).room (vAt a).cap
      (vAt a).preB (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer :=
  outerRetopAt_theM _ _ _ _ _ _

end ConLecheX86.F2.Compose.Supply.PartOuterRetopAt
