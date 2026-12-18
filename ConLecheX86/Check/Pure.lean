module

public import ConLeche.Kernel.CheckDecl
public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prelude
public import ConLeche.Frontend.Prepare
public import ConLeche.Kernel.NatOpPins
public import ConLeche.Cached.Decls

/-!
# The specification side: con-leche's pure checker

This module imports only con-leche, at the commit pinned in `lakefile.toml`.
-/

@[expose] public section

/-!
# What the checker's verdicts are compared with

Built ONLY from con-leche's own functions at the pinned commit, by their own names: the parse
`ConLeche.Frontend.parseChunks`, the preparation
`ConLeche.Frontend.preparePrelude`, the built-in prelude `ConLeche.Frontend.builtinPreludeE`, the pin list
`ConLeche.natOpPinSets` and the pure fold `ConLeche.checkDeclsPure` at `.verified` with `ConLeche.pureOps
.verified`. Nothing here is a copy of a con-leche function; each definition is a composition of them, in
the order con-leche's driver composes them for one export (`ConLeche.Driver.runArgs_accept`,
`ConLeche/Verify/Driver/Main.lean:333`), with the pure fold in place of the cached one.

* `PureAcceptsAt pins pre b`: con-leche parses `[b]`, and its pure fold accepts the parsed records prepared
  with the prelude `pre`, at the pin list `pins`.
* `PureAccepts b` (what an ACCEPT claims in the statements, `ClaimAcc`): `PureAcceptsAt` at SOME pin list and
  SOME prelude.
  con-leche's soundness theorems hold at every pin list and every prelude, so the corollaries (a model,
  no `False`) hold of it.
* `PureAcceptsOwn b`: the same at con-leche's OWN prelude and pin list, as its binary runs (stronger; see
  `pureAcceptsOwn_pureAccepts`). The statements do not name it.
* `pureVerdict b`: con-leche's pure verdict on `[b]` at its own prelude and pins, as its exit-code
  convention classes it (`ConLeche.CheckError.exitCode`). The statements do not name it.
-/

namespace ConLecheX86.Check

open ConLeche

/-- **con-leche's pure checker accepts `b` at the pin list `pins` and the prelude `pre`**: con-leche's
own parser reads the one chunk `b` into records `r`, and con-leche's pure fold, in verified mode, accepts
the records `preparePrelude pre r.decls` (the prelude's records first, then the file's). -/
def PureAcceptsAt (pins : List NatOpPinSet) (pre : Frontend.PreludeIx) (b : ByteArray) : Prop :=
  ∃ (r : Frontend.ParseResultD) (env : Env),
    Frontend.parseChunks [b] = .ok r ∧
    checkDeclsPure .verified (pureOps .verified) pins (Frontend.preparePrelude pre r.decls).toList = .ok env

/-- **What an ACCEPT claims**: con-leche's pure checker accepts `b` at some pin list and
some prelude. -/
def PureAccepts (b : ByteArray) : Prop :=
  ∃ (pins : List NatOpPinSet) (pre : Frontend.PreludeIx), PureAcceptsAt pins pre b

/-- **con-leche's pure checker accepts `b` at con-leche's own prelude and pins** (the binary's settings,
`runArgs_accept`, with the pure fold for the cached one). -/
def PureAcceptsOwn (b : ByteArray) : Prop :=
  ∃ pre, Frontend.builtinPreludeE = .ok pre ∧ PureAcceptsAt natOpPinSets pre b

theorem pureAcceptsOwn_pureAccepts {b : ByteArray} (h : PureAcceptsOwn b) : PureAccepts b := by
  obtain ⟨pre, -, h⟩ := h
  exact ⟨natOpPinSets, pre, h⟩

/-- A verdict, in con-leche's exit-code classes (`ConLeche.CheckError.exitCode`: `invalid` is 1, a
reject; `notImplemented` is 2, a decline; `internal` is 3). -/
inductive Verdict where
  | accept
  | reject
  | decline
  | error
  deriving DecidableEq, Repr

/-- The class of con-leche's error, as its exit codes class it. -/
def verdictOfError : CheckError → Verdict
  | .invalid _ => .reject
  | .notImplemented _ => .decline
  | .internal _ => .error

/-- **con-leche's pure verdict on `b`** at its own prelude and pins: a prelude that does not parse is an
error (con-leche's exit 3), a parse failure is its error's class, then the pure fold's outcome. -/
def pureVerdict (b : ByteArray) : Verdict :=
  match Frontend.builtinPreludeE with
  | .error _ => .error
  | .ok pre =>
    match Frontend.parseChunks [b] with
    | .error (e, _) => verdictOfError e
    | .ok r =>
      match checkDeclsPure .verified (pureOps .verified) natOpPinSets
          (Frontend.preparePrelude pre r.decls).toList with
      | .ok _ => .accept
      | .error e => verdictOfError e

/-- **con-leche's binary's verdict on `b`** (the composition of `ConLeche.Driver.runArgs_accept`,
`ConLeche/Verify/Driver/Main.lean:333`): its own prelude, parse and preparation, then the CACHED fold
`Cached.checkDecls` at `.verified`, its own pins and its literal bound `Cached.maxNatSizeDefault`. Stated beside
`pureVerdict`, for a comparison with the binary con-leche ships. -/
def driverVerdict (b : ByteArray) : Verdict :=
  match Frontend.builtinPreludeE with
  | .error _ => .error
  | .ok pre =>
    match Frontend.parseChunks [b] with
    | .error (e, _) => verdictOfError e
    | .ok r =>
      match Cached.checkDecls .verified natOpPinSets Cached.maxNatSizeDefault
          (Frontend.preparePrelude pre r.decls) with
      | .ok _ => .accept
      | .error (e, _) => verdictOfError e

/-- The return code of each verdict: con-leche's own exit codes. -/
def Verdict.code : Verdict → UInt64
  | .accept => 0
  | .reject => 1
  | .decline => 2
  | .error => 3

/-! ## Meaning lemmas about these definitions (opening no program) -/

/-- No error of con-leche is classed as an accept. -/
theorem verdictOfError_ne_accept (e : CheckError) : verdictOfError e ≠ .accept := by
  cases e <;> simp [verdictOfError]

/-- An accept of the pure verdict is `PureAcceptsOwn`, and the other way. -/
theorem pureVerdict_accept_iff (b : ByteArray) : pureVerdict b = .accept ↔ PureAcceptsOwn b := by
  unfold pureVerdict PureAcceptsOwn PureAcceptsAt
  constructor
  · intro h
    rcases hp : Frontend.builtinPreludeE with _ | pre
    · simp only [hp] at h; cases h
    · simp only [hp] at h
      rcases hr : Frontend.parseChunks [b] with ⟨e, _⟩ | r
      · simp only [hr] at h; exact absurd h (verdictOfError_ne_accept e)
      · simp only [hr] at h
        rcases hc : checkDeclsPure .verified (pureOps .verified) natOpPinSets
            (Frontend.preparePrelude pre r.decls).toList with e | env
        · simp only [hc] at h; exact absurd h (verdictOfError_ne_accept e)
        · exact ⟨pre, rfl, r, env, rfl, hc⟩
  · rintro ⟨pre, hpre, r, env, hr, henv⟩
    simp [hpre, hr, henv]

/-- The codes of the four verdicts are four different words. -/
theorem Verdict.code_injective {v w : Verdict} (h : v.code = w.code) : v = w := by
  cases v <;> cases w <;> first | rfl | (simp [Verdict.code] at h)

end ConLecheX86.Check
