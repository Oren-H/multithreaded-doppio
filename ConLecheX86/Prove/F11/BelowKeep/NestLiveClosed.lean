import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.BelowKeep.NestLiveC

open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop EnvDecOK)

variable (T : TierI) [XHost]

variable (hT : KeepsExtTop T)
variable (hE : EnvDecOK T)
include hT hE

end ConLecheX86.Prove.F11.BelowKeep.NestLiveC
