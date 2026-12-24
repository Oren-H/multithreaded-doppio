import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env.EnvFind

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Env.EnvFind (b1 b2 b3 b4 b5 any_frame)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_find := by rfl

variable [XHost]

theorem env_find_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find k) :
    envFindC.Meets 0 (Kraken.Labels.label! "env_find") :=
  envFind_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.EnvFind
