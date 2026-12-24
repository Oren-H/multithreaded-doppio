import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.NestN.Forms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Nest

variable (T : TierI) [XHost]

/-- **`ib_nest_seeds` with the environment image kept**: `NestN.seedsC` in `ibKWC`. -/
def seedsKC : Contract (IArgs T NestN.SdA) :=
  ibKWC T NestN.seedsSig (fun x => NsCells x.X x.ns)
    (fun x fe => @nestSeeds RState T.I x.mode fe x.ctx x.seeds x.ns) (Nest.nestW T (·.ns))

end ConLecheX86.Prove.F11.Nest
