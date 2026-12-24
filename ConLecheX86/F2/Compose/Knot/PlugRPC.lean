import ConLecheX86.F2.Compose.Knot.PlugLit
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Knot.PlugRP

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Knot.PlugRPC

/-- **`lit_proj` at every map** (`PlugLit.litProjAt`), the binder `hlit` of `PlugRP.reduceProjAt`. -/
theorem projLeavesAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugRP.ProjLeavesAt M V :=
  fun M _ hM V => ConLecheX86.F2.Compose.Knot.PlugLit.litProjAt M hM V

end ConLecheX86.F2.Compose.Knot.PlugRPC
