module

public import ConLecheX86.M4a.Core
public import ConLecheX86.M4a.ResWalk

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-- **The marking walk keeps the core's invariant**: after an answer of `resMarkH` at the view, with the
literal flags of the denoted environment, the state with the walk's store meets the invariant again. -/
def MarkOK (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) : Prop :=
  ∀ {P env : Env} {V : EnvV} {s : C.CS} {h : Handle} {e : Expr} {b : Bool} {st' : Store},
    KOK P env V s → (C.store s).decodeE h = some e →
    resMarkH (C.store s) V (natLitStored env) (strLitKept env, byteLitStored env) h = some (b, st') →
    KOK P env V (C.withStore s st')

end ConLecheX86.Link
