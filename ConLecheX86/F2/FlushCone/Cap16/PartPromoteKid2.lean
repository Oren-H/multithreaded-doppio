import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.Kid
open_if_ns ConLecheX86.Prove.Cap16.Kid ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

/-- The two blocks of `cap_promote_kid`. -/
def code : Program := Code.b_cap_promote_kid ++ Code.b_cap_promote_kid__keep

/-- The same program as the reader's run of the function. -/
theorem code_eq : code = Code.code_cap_promote_kid := rfl

section
variable {k : Nat} (hk : XInfixAt code k)
include hk

theorem infix_b0 : XInfixAt Code.b_cap_promote_kid k := infix_append_left hk

theorem infix_b1 : XInfixAt Code.b_cap_promote_kid__keep (k + Code.b_cap_promote_kid.length) :=
  infix_append_right hk

end

end ConLecheX86.F2.Prove.Cap16.Kid
