module

public import Doppio.Statement.Call
public import Doppio.Statement.Accepts
public import ConLecheX86.Check.TwoStepStatement

open Kraken.X64

/-!
# The part of the statement about the checker's two calls that the proof about the process uses

The statement about a text is `Strong.TwoStepSomeStatementOf code ro` (`ConLecheX86/Check/TwoStepStatement.lean`): the
text is closed and has the labels `cl_parse` and `cl_fold`; at every placement every call of the two returns on every
path, touching only what was handed over; the answer 0 (`ACCEPT`) of `cl_fold` means that con-leche's parser reads the
input and con-leche's plain checking function accepts what it read, at some prelude and some pin list. It also says this
of the first time a run is back at the return address, and that the text has no instruction beyond the x86-64 base set.

`TwoCalls code ro` is the statement without these last two parts: the proof about the process needs neither.
`twoCalls_of_statement` takes it from the statement.
-/

public section

namespace ConLecheX86.Check.Strong

/-- **What the proof about the process takes of the checker's text**: a part of `TwoStepSomeStatementOf`. -/
structure TwoCalls (code ro : Program) : Prop where
  /-- The text is closed. -/
  closed : ClosedText code ro
  /-- `cl_parse` is a label of its `.text`. -/
  parseEntry : V2.PARSE_ENTRY ∈ Kraken.Program.labels code
  /-- `cl_fold` is a label of its `.text`. -/
  foldEntry : V2.FOLD_ENTRY ∈ Kraken.Program.labels code
  /-- The two calls return, and an ACCEPT means `PureAccepts`. -/
  calls : TwoStepG ClaimSome code ro

/-- **The statement about the two calls gives it**, for every text. -/
theorem twoCalls_of_statement {code ro : Program} (h : TwoStepSomeStatementOf code ro) : TwoCalls code ro :=
  ⟨h.1.base, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **The two calls at a claim that follows.** -/
theorem twoStepG_mono {C C' : CallArgs → BitVec 64 → Prop} (h : ∀ a c, C a c → C' a c) {code ro : Program}
    (hS : TwoStepG C code ro) : TwoStepG C' code ro := by
  intro h64 _ k0 k1 hc hr
  obtain ⟨P, h1, h2⟩ := hS h64 k0 k1 hc hr
  refine ⟨P, h1, ?_⟩
  intro a w R ra t hP hlen hcall hin hapart
  exact eventually_weaken _ _ _ _
    (fun _ hst => ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, h _ _ hst.2.2.2.2⟩)
    (h2 a w R ra t hP hlen hcall hin hapart)

end ConLecheX86.Check.Strong
