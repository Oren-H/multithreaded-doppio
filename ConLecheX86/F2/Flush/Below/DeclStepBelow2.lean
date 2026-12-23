import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.BelowTop.DeclStep
import ConLecheX86.F2.Compose.BelowTop.DeclStep
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

noncomputable abbrev CWB (L2 : Lim2) (mkB : EnvV → Bodies) : CoreI := knotCoreF2 L2 mkB

noncomputable abbrev KWB (L2 : Lim2) (mkB : EnvV → Bodies) : ColdI (CWB L2 mkB) :=
  theColdF2 (CWB L2 mkB) (thePinArmsF2 (CWB L2 mkB))

end ConLecheX86.F2.Compose.BelowTop.DeclStep
