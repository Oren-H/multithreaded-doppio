import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86Text.Version26

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche
open ConLecheX86.Prove.F7.LitOk ConLecheX86.F2.Prove.F7.LitC

namespace ConLecheX86.F2.Prove.F7.LitOk

open_if_ns ConLecheX86.Prove

/-- The blocks above are the text of `lit_ok`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.lit_ok := by rfl

section Proof

variable [XHost]

/-- **`lit_ok`, the pinned text**, placed anywhere, meets `litOkX` at every mask from `env_find`'s contract. -/
theorem lit_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.lit_ok k) (μ : Nat)
    (hfind : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find")) :
    (litOkX μ).Meets 16 (Kraken.Labels.label! "lit_ok") :=
  litOk_meets_code (code_eq_text ▸ hk) μ hfind

/-- **`lit_ok`, the pinned text**, meets `litOkC`. -/
theorem lit_ok_meetsC {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.lit_ok k)
    (hfind : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find")) :
    litOkC.Meets 16 (Kraken.Labels.label! "lit_ok") :=
  litOkC_of_X fun μ => lit_ok_meets hk μ hfind

end Proof

end ConLecheX86.F2.Prove.F7.LitOk
