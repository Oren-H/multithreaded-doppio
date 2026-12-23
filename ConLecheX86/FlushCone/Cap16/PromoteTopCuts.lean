import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.FlushCone.Cap16.PartCode648

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.Top

open ConLecheX86.Prove.Cap16

variable [XHost]

def code : Program :=
  Code648.b_cap_promote ++ Code648.b_cap_promote__crec ++ Code648.b_cap_promote__value ++
    Code648.b_cap_promote__induct ++ Code648.b_cap_promote__ind ++ Code648.b_cap_promote__rec ++
    Code648.b_cap_promote__next ++ Code648.b_cap_promote__done

/-- **The cut labels**: the entry, the loop head, the five arms of the dispatch, and the exit. -/
inductive Cut where
  | entry
  | crec
  | value
  | induct
  | ind
  | recr
  | next
  | done
  deriving DecidableEq, Repr

section
variable {k : Nat} (hk : XInfixAt code k)
include hk

end

end ConLecheX86.Prove.Cap16.Top
