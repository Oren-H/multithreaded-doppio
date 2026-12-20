module

public import ConLeche.Kernel.CheckDecl
public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prelude
public import ConLeche.Frontend.Prepare
public import ConLeche.Kernel.NatOpPins
public import ConLeche.Kernel.Basis

/-!
# con-leche's pure checker with the `And` pin test accepts at its own prelude and its own pin list

`PureAcceptsOwnAnd b`: con-leche parses `b`; every record prepared with con-leche's OWN built-in prelude passes
con-leche's `And` pin test (`ConLeche.andPinOk`: a record that declares `And`, `And.intro` or `And.rec` and is not
the toolchain's `And` block fails it; con-leche's program makes this test before each record,
`ConLeche.Cached.declStep`, and con-leche's pure fold `checkDeclsPure` does not); and con-leche's pure fold, in
verified mode, accepts the prepared records at con-leche's OWN pin list `natOpPinSets`. DEFINITIONS ONLY.

This module imports only con-leche, at the commit pinned in `lakefile.toml`, and names its functions by their own
names: the parse `ConLeche.Frontend.parseChunks`, the preparation `ConLeche.Frontend.preparePrelude`, the built-in
prelude `ConLeche.Frontend.builtinPreludeE`, the pin test `ConLeche.andPinOk`, the pin list `ConLeche.natOpPinSets`
and the pure fold `ConLeche.checkDeclsPure` at `.verified` with `ConLeche.pureOps .verified`. Nothing here is a copy
of a con-leche function: the definition composes them in the order con-leche's driver composes them for one export,
with the pure fold in place of the cached one.
-/

@[expose] public section

namespace ConLecheX86.Check

open ConLeche

/-- **con-leche's pure checker with the `And` pin test accepts `b` at its own prelude and its own pin list**:
con-leche's parser reads the one chunk `b` into records `r`; every record prepared with con-leche's built-in
prelude passes con-leche's `And` pin test; con-leche's pure fold, in verified mode, accepts the prepared records at
con-leche's pin list `natOpPinSets`. -/
def PureAcceptsOwnAnd (b : ByteArray) : Prop :=
  ∃ (pre : Frontend.PreludeIx) (r : Frontend.ParseResultD) (env : Env),
    Frontend.builtinPreludeE = .ok pre ∧
    Frontend.parseChunks [b] = .ok r ∧
    (∀ d ∈ (Frontend.preparePrelude pre r.decls).toList, andPinOk d = true) ∧
    checkDeclsPure .verified (pureOps .verified) natOpPinSets
      (Frontend.preparePrelude pre r.decls).toList = .ok env

end ConLecheX86.Check
