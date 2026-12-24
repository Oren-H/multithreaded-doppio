import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.Placed3C16.Part2
import ConLecheX86.F2.Compose.Placed3C16.Part3
import ConLecheX86.F2.Compose.Placed3C16.Part4

open Kraken.X64

namespace ConLecheX86.F2.Compose.F8C16

open Kraken.X64.Parser X86WP X86WP.Mech

theorem res_walk_in3c16 : ConLecheX86.Text.Version29.fn.res_walk <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_res_walk

theorem kr_fresh_in3c16 : ConLecheX86.Text.Version29.fn.kr_fresh <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_kr_fresh

theorem kr_x_get_in3c16 : ConLecheX86.Text.Version29.fn.kr_x_get <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_kr_x_get

theorem lm_get_in3c16 : ConLecheX86.Text.F2.fn.lm_get <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_lm_get

theorem lm_put_in3c16 : ConLecheX86.Text.F2.fn.lm_put <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_lm_put

theorem kr_x_put_in3c16 : ConLecheX86.Text.Version29.fn.kr_x_put <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_kr_x_put

/-- **`AllF8` at the capped code**, every field discharged, no hypothesis. -/
theorem allF8_of3_c16 {ro : Program} (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version29.code ro V :=
  ConLecheX86.F2.Compose.F8.allF8_in V res_walk_in3c16 kr_fresh_in3c16 kr_x_get_in3c16 kr_x_put_in3c16
    lm_get_in3c16 lm_put_in3c16 ConLecheX86.F2.Compose.F8.kr_far_in3 ConLecheX86.F2.Compose.F8.kr_x2_in3

end ConLecheX86.F2.Compose.F8C16
