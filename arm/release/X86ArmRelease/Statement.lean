import X86Arm.Checker
import ConLecheX86.Check.TwoStepStatement

/-!
# What an ACCEPT of the AArch64 program means

`arm_of`: IF the two-call statement of the release holds of an x86-64 text (`Strong.TwoStepStatementOf`: an ACCEPT of
`cl_fold` means that con-leche's plain checking function accepts the input), then so does the statement about the
AArch64 program that `translateText` makes of that text, with the same meaning of ACCEPT. `Final.lean` puts in the
release's text and proof.
-/

namespace X86Arm.Release

open ConLecheX86.Check ConLecheX86.Check.Strong

/-- **The statement about the AArch64 program `q` of a checker.** -/
def ArmStatement (q : AProg) : Prop := TwoStep q ClaimAcc

theorem arm_of {code ro : XProg} (h : TwoStepStatementOf code ro) {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateText live L code ro = some q) : ArmStatement q :=
  translateText_twoStep h hq

end X86Arm.Release
