import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Env.ByteArrTest
import ConLecheX86.F2.Prove.Env.TestText
import ConLecheX86.F2.Prove.F9.PinsB.LitShape
import ConLecheX86.F2.Prove.Env.TestTextText
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeSmallText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Env.Tests

open ConLecheX86.Text.Version26

theorem lit_name_ok_text : fn.byte_env = fn.byte_env.take 24 ++ (codeName ++ fn.byte_env.drop 39) := by rfl

theorem byte_arr_ok_text : fn.byte_env = fn.byte_env.take 39 ++ (codeByteArr ++ fn.byte_env.drop 77) := by rfl

variable [XHost] {k ks kl : Nat}

/-- **`lit_name_ok`, the pinned text**, given `env_find`'s contract and `pin_eqe`'s read-only contract. -/
theorem lit_name_ok_meets (hk : XInfixAt fn.byte_env k) (hl : XInfixAt fn.lit_shape_ok kl)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    litNameC.Meets 0 (Kraken.Labels.label! "lit_name_ok") :=
  lit_name_ok_test (placed_mid lit_name_ok_text hk) ConLecheX86.F2.Prove.F9.PinsB.LitShape.slotsTie hef
    (ConLecheX86.F2.Prove.F9.PinsB.LitShape.Small.lit_shape_ok_meetsS hl hE)

/-- **`byte_arr_ok`, the pinned text**, given `env_find`'s contract and `pin_eqe`'s read-only contract. -/
theorem byte_arr_ok_meets (hk : XInfixAt fn.byte_env k) (hs : XInfixAt fn.nat_shape ks)
    (hl : XInfixAt fn.lit_shape_ok kl)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    byteArrC.Meets 0 (Kraken.Labels.label! "byte_arr_ok") :=
  byte_arr_ok_test (placed_mid byte_arr_ok_text hk) (nat_lit_ok_meets hk hs hef) (lit_name_ok_meets hk hl hef hE)

end ConLecheX86.F2.Prove.Env.Tests
