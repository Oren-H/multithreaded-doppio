import Leap.Statement.AtAsm
import Leap.Statement.TwoCalls
import Leap.Statement.OneCall
import Leap.Statement.CodeApart

/-!
# The theorems, each with a hole where its proof goes

Every theorem below is stated here and proved elsewhere: the proofs are distributed as an export of kernel terms
(`VERIFY.md`), and `lake comparator` checks that the export proves exactly these statements, with no axiom beyond
`propext`, `Quot.sound` and `Classical.choice`. The `sorry` of this file are the only ones of the project; each
stands for one proof of the export.
-/

namespace ConLecheX86.Check.Final

/-- The checker's assembly (`ConLecheX86.Text.F2`, read from `checker/asm/`) meets the statement of a call of its
one-call entry `cl_check`. -/
theorem f2_accept : ConLecheX86.Check.V2.AcceptF2 := sorry

/-- The checker's assembly meets the statement of its two calls, `cl_parse` and then `cl_fold`. -/
theorem f2_two_step : ConLecheX86.Check.V2.TwoStepF2 := sorry

end ConLecheX86.Check.Final

namespace ConLecheX86.Check

open Kraken (Labels WellFormedLayout Layout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- The premises of the statement can be met at every closed assembly program: the statement is never vacuous. -/
theorem acceptPremises_witness_v2 (code ro : Program) (hC : ClosedText code ro)
    (b pb : ByteArray) (wlen : Nat) (hsz : b.size + pb.size + wlen ≤ 2 ^ 44) :
    ∃ (H : Host) (k0 k1 : Nat) (a : CallArgs) (ra : Int64) (t : MachineData),
      (letI := H; Code code k0) ∧ (letI := H; Code ro k1) ∧
      a.b = b ∧ a.pb = pb ∧ a.wlen = wlen ∧
      (letI := H; Kraken.X64.SysV.Call STACK_ROOM
          (SepProp.Satisfies (callPre code ro k0 k1 a ∗ SepProp.emp)) ra t) ∧
      CallIn a t ∧ (letI := H; V2.CodeApart code k0 a t) ∧ (letI := H; ReturnOutside code k0 ra) := sorry

/-- The statement applies at that witness: its two conclusions hold there. -/
theorem acceptStatement_fires_v2 (code ro : Program) (hS : V2.AcceptStatementOf code ro)
    (h64 : System.Platform.numBits = 64) (b pb : ByteArray) (wlen : Nat)
    (hsz : b.size + pb.size + wlen ≤ 2 ^ 44) :
    ∃ (H : Host) (k0 k1 : Nat) (a : CallArgs) (ra : Int64) (t : MachineData),
      a.b = b ∧ a.pb = pb ∧ a.wlen = wlen ∧
      (letI := H; Code code k0) ∧ (letI := H; Code ro k1) ∧
      (letI := H; Kraken.X64.SysV.Call STACK_ROOM
          (SepProp.Satisfies (callPre code ro k0 k1 a ∗ SepProp.emp)) ra t) ∧
      CallIn a t ∧ (letI := H; V2.CodeApart code k0 a t) ∧ (letI := H; ReturnOutside code k0 ra) ∧
      (letI := H; V2.CheckConcl ClaimAcc code ro k0 k1 a SepProp.emp ra t) ∧
      (letI := H; V2.CheckConclFirst ClaimAcc code ro k0 k1 a SepProp.emp ra t) := sorry

end ConLecheX86.Check
