import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.UnfoldCode

set_option maxRecDepth 8192

theorem code_eq_text : ConLecheX86.Text.Version30.fn.unfold_def =
    codeUD ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA ++ codeUWC := by rfl

/-- `unfold_whnf_c`'s blocks inside the text of the file. -/
theorem uwc_at [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version30.fn.unfold_def k) :
    ∃ k', X86WP.XInfixAt ConLecheX86.F2.Prove.UwL.Code.code k' := by
  rw [code_eq_text] at hk
  exact ⟨_, hk.append_right⟩

end ConLecheX86.F2.Prove.F7.UnfoldCode
