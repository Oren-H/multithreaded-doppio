import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F10.BiInit.Meets

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F10.BiInit

theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.bi_init := by rfl

/-- **`bi_init` meets its contract** at the written text, placed anywhere in any host program. -/
theorem bi_init_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.bi_init k) {T : BiTabs}
    (hmk : BiMakers T) : (biInitC T).Meets 48 (Kraken.Labels.label! "bi_init") :=
  bi_init_meets_code (code_eq_text ▸ hk) hmk

end ConLecheX86.F2.Prove.F10.BiInit
