import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env.TblWord ConLecheX86.F2.Prove.Env.TblWord

namespace ConLecheX86.F2.Prove.Env.FindTable

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_find_table := by rfl

variable [XHost]

theorem env_find_table_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find_table k) :
    envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") :=
  findTable_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.FindTable
