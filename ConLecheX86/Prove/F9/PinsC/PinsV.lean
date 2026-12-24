import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.M6.PinsLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclRd)

namespace ConLecheX86.Prove.F9.PinsC

variable [XHost] (A : ArmsI)

/-! ## The pin state inside the view -/

/-! ## `dm_tp_check` -/

/-! ## `dm_cert_check` -/

end ConLecheX86.Prove.F9.PinsC
