import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Lvl.FlatMeets

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Lvl.Flat

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.lvl_flat := by rfl

/-- **`lvl_flat` of the pinned text meets `flatC`.** -/
theorem lvl_flat_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lvl_flat k) : flatC.Meets 0 (Kraken.Labels.label! "lvl_flat") :=
  lvl_flat_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Lvl.Flat
