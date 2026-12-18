import Leap.Statement.AtAsm

/-!
# The theorems, each with a hole where its proof goes

Every theorem below is stated here and proved elsewhere: the proofs are distributed as an export of kernel terms
(`VERIFY.md`), and `lake comparator` checks that the export proves exactly these statements, with no axiom beyond
`propext`, `Quot.sound` and `Classical.choice`. The `sorry` of this file are the only ones of the project; each
stands for one proof of the export.
-/

namespace ConLecheX86.Check.Final

/-- The checker's assembly (`ConLecheX86.Text.Version5`, read from `checker/asm/`) meets the statement of a call of
its one-call entry `cl_check`. -/
theorem version5_accept : ConLecheX86.Check.Strong.AcceptVersion5 := sorry

/-- The checker's assembly meets the statement of its two calls, `cl_parse` and then `cl_fold`. -/
theorem version5_two_step : ConLecheX86.Check.Strong.TwoStepVersion5 := sorry

end ConLecheX86.Check.Final

/-! The four theorems below are about every closed assembly program, not about this checker alone: the premises
of the statement can hold, and the statement applies where they hold. So the statement is not vacuous. -/

namespace ConLecheX86.Check.Strong.Meaning

open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- **The premises of the strong one-call statement are met at every closed text, with any value in `rax`**: for
every input and work length (together at most `2^44` bytes) and every 64-bit word `v`, one placement, one call
record with these bytes and one return address outside the text meet the premises with `rax = v` at the entry. -/
theorem premises_witness_strong (code ro : Program) (hC : ConLecheX86.Check.ClosedText code ro)
    (b : ByteArray) (wlen : Nat) (hsz : b.size + wlen ≤ 2 ^ 44) (v : UInt64) :
    ∃ (H : Host) (k0 k1 : Nat) (a : CallArgs) (ra : Int64) (t : MachineData),
      (letI := H; Code code k0) ∧ (letI := H; Code ro k1) ∧
      a.b = b ∧ a.wlen = wlen ∧ t.regs.rax = v ∧
      (letI := H; Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ SepProp.emp)) ra t) ∧
      CallIn a t ∧ (letI := H; CodeApart code k0 a t) ∧ (letI := H; ReturnOutside code k0 ra) := sorry

/-- **The strong one-call statement applies at the witness**: at every text that meets it, on a 64-bit platform,
for every input and work length up to the bound, a call that meets every premise has the statement's two
conclusions. -/
theorem acceptStatement_fires_strong (code ro : Program) (hS : AcceptStatementOf code ro)
    (h64 : System.Platform.numBits = 64) (b : ByteArray) (wlen : Nat) (hsz : b.size + wlen ≤ 2 ^ 44) :
    ∃ (H : Host) (k0 k1 : Nat) (a : CallArgs) (ra : Int64) (t : MachineData),
      a.b = b ∧ a.wlen = wlen ∧
      (letI := H; Code code k0) ∧ (letI := H; Code ro k1) ∧
      (letI := H; Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ SepProp.emp)) ra t) ∧
      CallIn a t ∧ (letI := H; CodeApart code k0 a t) ∧ (letI := H; ReturnOutside code k0 ra) ∧
      (letI := H; CheckConcl ClaimAcc code ro k0 k1 a SepProp.emp ra t) ∧
      (letI := H; CheckConclFirst ClaimAcc code ro k0 k1 a SepProp.emp ra t) := sorry

/-- **The premises of the strong two-step statement are met at every closed text**: for every input `b` and work
bytes `w` (together at most `2^44` bytes), one placement, one call record with these bytes, one return address
outside the text and two entry states meet the premises of the first call (`callPre a ∗ emp`) and of the second
call with the bytes `w` (`callPreFold a w ∗ emp`: the work region with `w` and the text's image, no input cells). -/
theorem pairPremises_witness_strong (code ro : Program) (hC : ConLecheX86.Check.ClosedText code ro)
    (b : ByteArray) (w : List (BitVec 8)) (hsz : b.size + w.length ≤ 2 ^ 44) :
    ∃ (H : Host) (k0 k1 : Nat) (a : CallArgs) (ra : Int64) (t1 t2 : MachineData),
      (letI := H; Code code k0) ∧ (letI := H; Code ro k1) ∧
      a.b = b ∧ a.wlen = w.length ∧
      (letI := H; Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ SepProp.emp)) ra t1) ∧
      CallIn a t1 ∧ (letI := H; CodeApart code k0 a t1) ∧ (letI := H; ReturnOutside code k0 ra) ∧
      (letI := H; Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ SepProp.emp)) ra t2) ∧
      CallIn a t2 ∧ (letI := H; CodeApart code k0 a t2) := sorry

/-- **The strong two-step statement applies at the witness**: at every text that meets it, on a 64-bit platform,
for every input `b` and work bytes `w` up to the bound, at the witness's placement, the "eventually" form gives
some `P` with the first call's conclusion at `t1` and, when `P a w`, the second call's conclusion at `t2`; the
first-return form gives the same with its own `P`. -/
theorem twoStep_fires_strong (code ro : Program) (hS : TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64) (b : ByteArray) (w : List (BitVec 8)) (hsz : b.size + w.length ≤ 2 ^ 44) :
    ∃ (H : Host) (k0 k1 : Nat) (a : CallArgs) (ra : Int64) (t1 t2 : MachineData),
      (letI := H; Code code k0) ∧ (letI := H; Code ro k1) ∧
      a.b = b ∧ a.wlen = w.length ∧
      (letI := H; Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ SepProp.emp)) ra t1) ∧
      CallIn a t1 ∧ (letI := H; CodeApart code k0 a t1) ∧ (letI := H; ReturnOutside code k0 ra) ∧
      (letI := H; Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ SepProp.emp)) ra t2) ∧
      CallIn a t2 ∧ (letI := H; CodeApart code k0 a t2) ∧
      (∃ P : CallArgs → List (BitVec 8) → Prop,
        (letI := H; ParseConcl P code ro k0 k1 a SepProp.emp ra t1) ∧
        (P a w → (letI := H; FoldConcl ClaimAcc code ro k0 k1 a SepProp.emp ra t2))) ∧
      (∃ P : CallArgs → List (BitVec 8) → Prop,
        (letI := H; ParseConclFirst P code ro k0 k1 a SepProp.emp ra t1) ∧
        (P a w → (letI := H; FoldConclFirst ClaimAcc code ro k0 k1 a SepProp.emp ra t2))) := sorry

end ConLecheX86.Check.Strong.Meaning
