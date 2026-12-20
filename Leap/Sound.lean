module

public import Leap.Statement.AtAsm
public import ConLeche.Model.IndTier
public import ConLeche.Model.StreamConsts
public import ConLeche.Verify.Frontend.Prepare
public import ConLeche.Verify.Cached.PureRun
public import ConLeche.Verify.Frontend.FileFalse

/-!
# What an ACCEPT is worth: no proof of `False` in the file

The theorems of `Challenge.lean` end in con-leche's own words: an ACCEPT means `PureAcceptsOwnAnd` of the input
(`Leap/Statement/OwnAnd.lean`), that is, con-leche's pure fold accepts the file's records. What such an accept is
worth is a theorem of con-leche's package (`ConLeche.Model.no_proof_of_False_pure`): the environment the fold
returns holds no constant whose type is `False`, for every model `V` of con-leche's `SetTheory`.

This module joins the two inside Lean, so that no reader has to match the conclusion of one theorem with the
premise of the other by hand, and states the result about the FILE, with no checker in it:

* `NoProofOfFalse b`: con-leche's parser reads the bytes `b` as records, and no record that declares a constant
  (a definition, a theorem, an opaque, an axiom) declares one of the type `False` or of the type `Empty`;
* `ClaimSound a c`: `c = ACCEPT → NoProofOfFalse a.b`;
* `acceptStatement_sound`, `twoStepStatement_sound`: a program that meets the strong statement of one call, or of
  the two calls, meets it with the claim `ClaimSound`. These hold for every assembly program;
* `version5_accept_sound`, `version5_two_step_sound`: the two at the checker's text, from `AcceptVersion5` and
  `TwoStepVersion5`, the statements that `Challenge.lean` holds and the export of the proofs proves.

Every other clause of the statements (the call returns on every path, the accesses are checked, the registers are
kept) is carried over unchanged. The proofs are here, in source.

A second claim asks for less reading still. `ClaimText a c` is `c = ACCEPT → ¬ ConLeche.jsonWithTheoremFalse [a.b]`:
the bytes of the file are not con-leche's own template of a JSON file that declares a theorem of the type `False`
(`ConLeche/Accepts.lean`, the predicate of con-leche's main corollary). It is a statement about the text of the
file: no parser is in it. It follows from `ClaimSound` by con-leche's `parseChunks_jsonWithTheoremFalse`
(`version5_accept_text`, `version5_two_step_text`). It says less than `ClaimSound`: the template is one way of
writing such a theorem, the exporter's.

What a reader has to read of con-leche for the meaning `ClaimSound` of an ACCEPT: its parser (`Frontend.parseChunks`), the
records it returns (`Declaration`, `ConstantVal`, `Expr`), which constant a record declares
(`Cached.Declaration.Declares`, six lines), the two names, and the one premise, a model of its `SetTheory`.
con-leche's prelude, its pin list and its checker are no longer part of the meaning: they are steps of the proof.
-/

@[expose] public section

namespace ConLecheX86.Check.Strong

open ConLeche
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

universe w

/-! ## 1. The claim -/

/-- **No proof of `False` in the file `b`**: con-leche's parser reads the bytes `b` as the records `r.decls`, and no
record that declares a constant declares one of the type `False`, or of the type `Empty`. Which constant a record
declares is con-leche's `Cached.Declaration.Declares`: a definition, a theorem and an opaque declare their header;
so does an axiom, unless it is a record of the name `sorryAx` (the checker stores nothing for it, and a file that
uses the name is not accepted) or of the name `Quot.sound` (the checker compares it with its own). -/
def NoProofOfFalse (b : ByteArray) : Prop :=
  ∃ r : Frontend.ParseResultD,
    Frontend.parseChunks [b] = .ok r ∧
    ∀ d ∈ r.decls, ∀ cv : ConstantVal, Cached.Declaration.Declares d cv →
      cv.type ≠ .const falseName [] ∧ cv.type ≠ .const emptyName []

/-- **What a return code claims, in the end**: an ACCEPT, that the input holds no proof of `False`; any other
code, nothing. -/
def ClaimSound (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → NoProofOfFalse a.b

/-- No theorem of the file states `False`: `NoProofOfFalse` at a theorem record. -/
theorem NoProofOfFalse.theorem_ne_false {b : ByteArray} (h : NoProofOfFalse b) :
    ∃ r : Frontend.ParseResultD, Frontend.parseChunks [b] = .ok r ∧
      ∀ (cv : ConstantVal) (value : Expr), Declaration.thmDecl cv value ∈ r.decls →
        cv.type ≠ .const falseName [] := by
  obtain ⟨r, hparse, hall⟩ := h
  exact ⟨r, hparse, fun cv value hmem => (hall _ hmem cv rfl).1⟩

/-- Along an accepting run of con-leche's pure fold, a stored constant stays stored, and every record's declared
constant is stored with its declared type. -/
theorem pureRun_declares {pins : List NatOpPinSet} {ds : List Declaration} {E E' : Env}
    (h : PureRun pins ds E E') :
    (∀ c ∈ E.consts, c ∈ E'.consts) ∧
    ∀ pd ∈ ds, ∀ cv : ConstantVal, Cached.Declaration.Declares pd cv →
      ∃ c ∈ E'.consts, c.toConstantVal.type = cv.type := by
  induction h with
  | nil E => exact ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | @cons d ds E E₁ E' hstep _ ih =>
    obtain ⟨hkeep, hdecl⟩ := ih
    have hpush : ∀ c ∈ E.consts, c ∈ E₁.consts := by
      intro c hc
      rw [Cached.checkDecl_pushes hstep]
      exact List.mem_append_right _ hc
    refine ⟨fun c hc => hkeep c (hpush c hc), fun pd hmem cv hcv => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · obtain ⟨c, hc, -, -, hty⟩ := Cached.checkDecl_declares hstep hcv
      exact ⟨c, hkeep c hc, hty⟩
    · exact hdecl pd hmem cv hcv

/-- What con-leche's pure fold accepts, it stores: every record's declared constant is in the environment the fold
returns, with its declared type. -/
theorem checkDeclsPure_declares {pins : List NatOpPinSet} {ds : List Declaration} {env : Env}
    (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env)
    {pd : Declaration} (hmem : pd ∈ ds) {cv : ConstantVal} (hcv : Cached.Declaration.Declares pd cv) :
    ∃ c ∈ env.consts, c.toConstantVal.type = cv.type :=
  (pureRun_declares (PureRun.of_foldlM ds h)).2 pd hmem cv hcv

/-- con-leche's theorem, at what the statements name and about the file: what `PureAcceptsOwnAnd` accepts holds no
proof of `False`. The steps: every record of the file is a record of the fold's input
(`Frontend.mem_preparePrelude`); the fold stores what a record declares (`checkDeclsPure_declares`); and no
constant the fold stores has the type `False` or `Empty` (`ConLeche.Model.no_proof_of_False_pure`,
`no_proof_of_Empty_pure`). -/
theorem noProofOfFalse_of_pureAcceptsOwnAnd (V : Type w) [SetTheory V] {b : ByteArray}
    (h : PureAcceptsOwnAnd b) : NoProofOfFalse b := by
  obtain ⟨pre, r, env, -, hparse, -, hfold⟩ := h
  refine ⟨r, hparse, fun d hd cv hcv => ?_⟩
  have hmem : d ∈ (Frontend.preparePrelude pre r.decls).toList :=
    Array.mem_toList_iff.mpr (Frontend.mem_preparePrelude hd)
  obtain ⟨c, hc, hty⟩ := checkDeclsPure_declares hfold hmem hcv
  exact ⟨fun hF => ConLeche.Model.no_proof_of_False_pure V hfold c hc (hty.trans hF),
    fun hE => ConLeche.Model.no_proof_of_Empty_pure V hfold c hc (hty.trans hE)⟩

/-- The statements' claim gives the claim `ClaimSound`. -/
theorem claimSound_of_claimAcc (V : Type w) [SetTheory V] (a : CallArgs) (c : BitVec 64)
    (h : ClaimAcc a c) : ClaimSound a c :=
  fun hc => noProofOfFalse_of_pureAcceptsOwnAnd V (h hc)

/-- **The text of the file is not a file that declares a theorem of the type `False`**, in the shape con-leche's
main corollary names (`ConLeche.jsonWithTheoremFalse`: the exporter's four lines for such a theorem, in order,
with anything before, between and after them). A statement about the bytes of the file as text: no parser. -/
def ClaimText (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → ¬ ConLeche.jsonWithTheoremFalse [a.b]

/-- A file with no proof of `False` among its records is not, as text, a file that declares a theorem of the
type `False`: such a text parses to a theorem record of that type (`Frontend.parseChunks_jsonWithTheoremFalse`). -/
theorem NoProofOfFalse.not_json {b : ByteArray} (h : NoProofOfFalse b) : ¬ ConLeche.jsonWithTheoremFalse [b] := by
  intro hjson
  obtain ⟨r, hparse, hall⟩ := h
  obtain ⟨cv, vl, hty, hmem⟩ := Frontend.parseChunks_jsonWithTheoremFalse hjson hparse
  exact (hall _ hmem cv rfl).1 hty

/-- The claim about the records gives the claim about the text. -/
theorem claimText_of_claimSound (a : CallArgs) (c : BitVec 64) (h : ClaimSound a c) : ClaimText a c :=
  fun hc => (h hc).not_json

/-! ## 2. A statement holds at every claim that follows from its own -/

/-- `FirstReach` at a weaker postcondition. -/
theorem firstReach_weaken {trans : MachineState → (MachineState → Prop) → Prop} {stop p q : MachineState → Prop}
    (h : ∀ s, p s → q s) {s : MachineState} (e : FirstReach trans stop p s) : FirstReach trans stop q s := by
  induction e with
  | done s hs hp => exact .done s hs (h s hp)
  | step s mid hn ht _ ih => exact .step s mid hn ht ih

variable {C C' : CallArgs → BitVec 64 → Prop}

theorem returnedWith_mono [Host] (h : ∀ a c, C a c → C' a c) {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (hr : ReturnedWith C code ro k0 k1 a R ra t st) : ReturnedWith C' code ro k0 k1 a R ra t st := by
  unfold ReturnedWith at hr ⊢
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, h _ _ hr.2.2.2.2⟩

theorem returnedFold_mono [Host] (h : ∀ a c, C a c → C' a c) {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (hr : ReturnedFold C code ro k0 k1 a R ra t st) : ReturnedFold C' code ro k0 k1 a R ra t st := by
  unfold ReturnedFold at hr ⊢
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, h _ _ hr.2.2.2.2⟩

/-- **The one-call form at a claim that follows.** -/
theorem acceptStatementWith_mono (h : ∀ a c, C a c → C' a c) {code ro : Program}
    (hS : AcceptStatementWith C code ro) : AcceptStatementWith C' code ro := by
  obtain ⟨hclosed, hG, hF⟩ := hS
  refine ⟨hclosed, ?_, ?_⟩
  · intro h64 _ k0 k1 hc hr a R ra t hcall hin hapart
    exact eventually_weaken _ _ _ _ (fun _ hst => returnedWith_mono h hst)
      (hG h64 k0 k1 hc hr a R ra t hcall hin hapart)
  · intro h64 _ k0 k1 hc hr a R ra t hcall hin hapart hout
    exact firstReach_weaken (fun _ hst => returnedWith_mono h hst)
      (hF h64 k0 k1 hc hr a R ra t hcall hin hapart hout)

/-- **The two-step form at a claim that follows.** -/
theorem twoStepStatementWith_mono (h : ∀ a c, C a c → C' a c) {code ro : Program}
    (hS : TwoStepStatementWith C code ro) : TwoStepStatementWith C' code ro := by
  obtain ⟨hclosed, hparse, hfold, hG, hF⟩ := hS
  refine ⟨hclosed, hparse, hfold, ?_, ?_⟩
  · intro h64 _ k0 k1 hc hr
    obtain ⟨P, h1, h2⟩ := hG h64 k0 k1 hc hr
    refine ⟨P, h1, ?_⟩
    intro a w R ra t hP hlen hcall hin hapart
    exact eventually_weaken _ _ _ _ (fun _ hst => returnedFold_mono h hst)
      (h2 a w R ra t hP hlen hcall hin hapart)
  · intro h64 _ k0 k1 hc hr
    obtain ⟨P, h1, h2⟩ := hF h64 k0 k1 hc hr
    refine ⟨P, h1, ?_⟩
    intro a w R ra t hP hlen hcall hin hapart hout
    exact firstReach_weaken (fun _ hst => returnedFold_mono h hst)
      (h2 a w R ra t hP hlen hcall hin hapart hout)

/-! ## 3. The statements, with an ACCEPT that means no proof of `False` -/

/-- **One call, every assembly program**: a program that meets the strong one-call statement meets it with the
claim that an ACCEPT means no proof of `False`. -/
theorem acceptStatement_sound (V : Type w) [SetTheory V] {code ro : Program}
    (hS : AcceptStatementOf code ro) : AcceptStatementWith ClaimSound code ro :=
  acceptStatementWith_mono (claimSound_of_claimAcc V) hS

/-- **Two calls, every assembly program.** -/
theorem twoStepStatement_sound (V : Type w) [SetTheory V] {code ro : Program}
    (hS : TwoStepStatementOf code ro) : TwoStepStatementWith ClaimSound code ro :=
  twoStepStatementWith_mono (claimSound_of_claimAcc V) hS

/-- **One call, the checker's assembly**: from the statement that `Challenge.lean` states and the export proves
(`ConLecheX86.Check.Final.version5_accept`), an ACCEPT of `cl_check` means no proof of `False`. -/
theorem version5_accept_sound (V : Type w) [SetTheory V] (h : AcceptVersion5) :
    AcceptStatementWith ClaimSound ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata :=
  acceptStatement_sound V h

/-- **Two calls, the checker's assembly**: from `ConLecheX86.Check.Final.version5_two_step`, an ACCEPT of
`cl_fold` means no proof of `False` in the input of `cl_parse`. -/
theorem version5_two_step_sound (V : Type w) [SetTheory V] (h : TwoStepVersion5) :
    TwoStepStatementWith ClaimSound ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata :=
  twoStepStatement_sound V h

/-! ## 4. The statements, with an ACCEPT that is about the text of the file -/

/-- **One call, every assembly program**: with the claim `ClaimText`. -/
theorem acceptStatement_text (V : Type w) [SetTheory V] {code ro : Program}
    (hS : AcceptStatementOf code ro) : AcceptStatementWith ClaimText code ro :=
  acceptStatementWith_mono claimText_of_claimSound (acceptStatement_sound V hS)

/-- **Two calls, every assembly program**: with the claim `ClaimText`. -/
theorem twoStepStatement_text (V : Type w) [SetTheory V] {code ro : Program}
    (hS : TwoStepStatementOf code ro) : TwoStepStatementWith ClaimText code ro :=
  twoStepStatementWith_mono claimText_of_claimSound (twoStepStatement_sound V hS)

/-- **One call, the checker's assembly**: an ACCEPT of `cl_check` means that the text of the input is not a file
that declares a theorem of the type `False`. -/
theorem version5_accept_text (V : Type w) [SetTheory V] (h : AcceptVersion5) :
    AcceptStatementWith ClaimText ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata :=
  acceptStatement_text V h

/-- **Two calls, the checker's assembly.** -/
theorem version5_two_step_text (V : Type w) [SetTheory V] (h : TwoStepVersion5) :
    TwoStepStatementWith ClaimText ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata :=
  twoStepStatement_text V h

end ConLecheX86.Check.Strong
