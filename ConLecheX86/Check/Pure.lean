module

public import ConLeche.Kernel.CheckDecl
public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prelude
public import ConLeche.Frontend.Prepare
public import ConLeche.Kernel.NatOpPins

/-!
# con-leche's side of the statement: what it means that con-leche's plain checking function accepts an input

Built only from con-leche's own functions, by their own names: the parse `ConLeche.Frontend.parseChunks`, the
preparation `ConLeche.Frontend.preparePrelude`, the built-in prelude `ConLeche.Frontend.builtinPreludeE`, the pin
list `ConLeche.natOpPinSets` and the plain fold `ConLeche.checkDeclsPure` in the mode `.verified` with
`ConLeche.pureOps .verified`. Each definition is a composition of them, in the order in which con-leche's program
composes them for one export (`ConLeche.Driver.runArgs_accept`), with the plain fold in the place of the cached one.

* `PureAcceptsAt pins pre b`: con-leche parses `b`, and its plain fold accepts the parsed records, prepared with the
  prelude `pre`, at the pin list `pins`.
* `PureAccepts b`: the same at SOME pin list and SOME prelude.
* `PureAcceptsOwn b`: the same at con-leche's OWN built-in prelude and pin list.
-/

@[expose] public section

namespace ConLecheX86.Check

open ConLeche

/-- **con-leche's plain checking function accepts `b` at the pin list `pins` and the prelude `pre`**: con-leche's own
parser reads the one chunk `b` into records `r`, and con-leche's plain fold, in verified mode, accepts the records
`preparePrelude pre r.decls` (the prelude's records first, then the file's). -/
def PureAcceptsAt (pins : List NatOpPinSet) (pre : Frontend.PreludeIx) (b : ByteArray) : Prop :=
  ∃ (r : Frontend.ParseResultD) (env : Env),
    Frontend.parseChunks [b] = .ok r ∧
    checkDeclsPure .verified (pureOps .verified) pins (Frontend.preparePrelude pre r.decls).toList = .ok env

/-- **con-leche's plain checking function accepts `b`** at some pin list and some prelude. -/
def PureAccepts (b : ByteArray) : Prop :=
  ∃ (pins : List NatOpPinSet) (pre : Frontend.PreludeIx), PureAcceptsAt pins pre b

/-- **con-leche's plain checking function accepts `b` at con-leche's own prelude and pin list.** -/
def PureAcceptsOwn (b : ByteArray) : Prop :=
  ∃ pre, Frontend.builtinPreludeE = .ok pre ∧ PureAcceptsAt natOpPinSets pre b

/-- Acceptance at con-leche's own prelude and pin list is acceptance at some prelude and some pin list. -/
theorem pureAcceptsOwn_pureAccepts {b : ByteArray} (h : PureAcceptsOwn b) : PureAccepts b := by
  obtain ⟨pre, -, h⟩ := h
  exact ⟨natOpPinSets, pre, h⟩

end ConLecheX86.Check
