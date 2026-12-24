import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.F2.Prove.Env.LitRes

open_if_ns ConLecheX86.Prove.Env.LitRes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes

/-- The blocks above are the text of `env_lit_res`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.env_lit_res := by rfl

variable [XHost]

/-- **`env_lit_res`, the pinned text**, placed anywhere in any host program, meets `litResC`: for every name handle
`n < 2^32`, every arena and H area whose fifteen literal slots name handles inside the arena, every caller's frame and
return address, the call returns with the System V registers and `rax rsi rdi r8 .. r11` kept, the arena and the H area
unchanged, and the word at `S + 704` equal to `litWord`. -/
theorem env_lit_res_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.env_lit_res k) :
    litResC.Meets 0 (Kraken.Labels.label! "env_lit_res") :=
  env_lit_res_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.LitRes
