import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Meets
import ConLecheX86.F2.Prove.F7.ByteLit.Text

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F7.ReduceByte

/-- **`reduce_byte` meets its contract** at every placement of the pinned text's file `reduce_byte`: the byte array arms
of the literal reductions (`M3c.reduceByteH`), relative to the knot family below, `lit_ok` and `st_mk_natlit`. -/
theorem reduce_byte_meets [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.reduce_byte k) {nc : Nat} (hnc : nc ≤ 65536)
    (hlit : (litByteK V nc).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit")) (hview : LitView V)
    (f : Nat) (hKB : KnotBelow V K (f + 1)) :
    (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte") :=
  reduce_byte_meets_code V K (by rw [ConLecheX86.F2.Prove.F7.ByteLit.reduce_byte_text]; exact hk) hnc hlit hmk hview f hKB

end ConLecheX86.F2.Prove.F7.ReduceByte
