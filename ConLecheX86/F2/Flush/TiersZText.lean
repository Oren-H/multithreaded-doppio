import ConLecheX86.F2.Flush.TiersZ
import ConLecheX86Text.Version37
import ConLecheX86.Check.Final

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt nb)

namespace ConLecheX86.F2.Flush.Tiers

namespace Z

section Proof

variable [XHost]

omit [XHost] in
/-- **The blocks are the text**, checked by the kernel. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.cap_tiers := by rfl

omit [XHost] in
set_option maxRecDepth 20000 in
/-- **The file of the second run ends with `cap_tiers_2`**. -/
theorem code2_split : ConLecheX86.Text.Version37.fn.cap_again
    = ConLecheX86.Text.Version37.fn.cap_again.take (ConLecheX86.Text.Version37.fn.cap_again.length - code2.length) ++ code2 := by rfl

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

theorem cap_tiers_meets {k k2 : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.cap_tiers k) (hk2 : XInfixAt ConLecheX86.Text.Version37.fn.cap_again k2) : CapTiersZMeets := by
  cases hrun : SecondRun.on
  · exact cap_tiers_meets_code (code_eq_text ▸ hk) hrun
  · rw [code2_split] at hk2
    exact cap_tiers_2_meets_code (ConLecheX86.Check.Final.xinfix_append_right hk2) hrun

end Proof

end Z

end ConLecheX86.F2.Flush.Tiers
