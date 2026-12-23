import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import X86WP.Core

open Kraken.X64

namespace ConLecheX86.Hand.Check.Ua596Tie

set_option maxRecDepth 1000000

open X86WP (XHost XInfixAt)

/-- `unfold_def.s` in the tree: `unfold_def`'s and `whnf_core_ua`'s blocks (`WhnfCoreUaCode.codeUD`, `codeUA`),
then the tree's `unfold_whnf_c` blocks. -/
theorem unfold_def_eq : ConLecheX86.Text.Version14.fn.unfold_def =
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUD ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC := by rfl

/-- `whnf_core_ua`'s blocks inside the tree's program of `unfold_def.s`. -/
theorem codeUA_infix [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.unfold_def k) :
    ∃ k', XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k' := by
  rw [unfold_def_eq] at hk
  exact ⟨_, hk.append_left.append_right⟩

end ConLecheX86.Hand.Check.Ua596Tie
