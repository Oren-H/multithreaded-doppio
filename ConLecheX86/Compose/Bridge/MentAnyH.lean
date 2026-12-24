import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.View.HView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw)
open ConLecheX86.Compose.Bridge.RfvK (keptOf keptOf_wb keptOf_gen keptOf_walk)
open ConLecheX86.Compose.Bridge.MentAnyK (bw_toNat)

namespace ConLecheX86.Compose.Bridge.MentAnyH

variable [XHost]

omit [XHost] in
/-- The one-cell list of the H slot names one handle: the cell's value. -/
theorem names_one (v : BitVec 32) : names [v] = [v.toNat] := rfl

end ConLecheX86.Compose.Bridge.MentAnyH
