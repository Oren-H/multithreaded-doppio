import ConLecheX86.F2.Prove.F10.HoistKOfC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Prove.F10.Prep

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-- **`pr_hoist`'s code meets the keep contract `hoistTC`** at every placement `k`. -/
theorem pr_hoist_meets_codeK {k : Nat} (hk : XInfixAt code k) :
    hoistTC.Meets 664 (Kraken.Labels.label! "pr_hoist") :=
  pr_hoist_meets_codeK_of (fun hk => r_vprobeK hk) hk

end ConLecheX86.F2.Prove.F10.HoistC16
