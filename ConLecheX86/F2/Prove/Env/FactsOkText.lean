import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Model ConLecheX86.Model.Kept ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.Env.FactsOk

open ConLecheX86.Prove.Env.FactsOk
open ConLecheX86.F2.Prove.Env (EnvRep nw)

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_facts_ok := by rfl

variable [XHost]

theorem env_facts_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_facts_ok k) :
    factsOkC.Meets 0 (Kraken.Labels.label! "env_facts_ok") :=
  env_facts_ok_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.FactsOk
