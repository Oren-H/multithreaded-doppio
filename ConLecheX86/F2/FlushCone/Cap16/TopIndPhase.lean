import ConLecheX86.FlushCone.Cap16.TopIndPhase
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote

variable [X86WP.XHost]

/-- After `cap_promote_list` on `all`. -/
abbrev AtAll {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop :=
  Inv x gh ConLecheX86.Prove.Cap16.Top.curAll ConLecheX86.Prove.Cap16.Top.hsAll

/-- After `cap_promote_list` on the constructors. -/
abbrev AtCtors {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop :=
  Inv x gh ConLecheX86.Prove.Cap16.Top.curCtors CInfoH.hs

end ConLecheX86.F2.Prove.Cap16.Top
