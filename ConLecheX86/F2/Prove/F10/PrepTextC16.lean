import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F10.PrepTwinMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.F2.Prove.F10.Prep

namespace ConLecheX86.F2.Prove.F10.PrepareC16

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.pr_prepare := by rfl

variable [XHost]

theorem pr_prepareT_meets {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.pr_prepare k) {dh : Nat} (hdh : dh + 48 < 2 ^ 64)
    (hh : (F2.Prove.F10.PrepTwinC16.hoistCK H K).Meets dh (Kraken.Labels.label! "pr_hoist")) :
    (F2.Prove.F10.PrepTwinC16.prPrepCK H K).Meets (dh + 48)
      (Kraken.Labels.label! "pr_prepare") :=
  prPrepareT_meets_code K (code_eq_text ▸ hk) hdh hh

end ConLecheX86.F2.Prove.F10.PrepareC16
