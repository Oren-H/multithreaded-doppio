import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env.EnvFindX

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.EnvFind
open ConLecheX86.Prove.Env.EnvFind (any_frame)
variable [XHost]

theorem env_find_meetsX {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find k) :
    envFindX.Meets 0 (Kraken.Labels.label! "env_find") :=
  envFind_meets_codeX (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.EnvFindX
