module

public import ConLecheX86.F2.Models.StrictLink

@[expose] public section

namespace ConLecheX86.Link.StrictStated

open ConLeche ConLecheX86.Model ConLecheX86.Link

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-- The raw stack against the pure stack (innermost first; the head entry's binder level is the length of
the rest): each entry decodes to a raw domain `A`, the pure entry is `A` opened at the fvars of the binders
outside it, and the fvar of that binder carries the pure entry as its type. -/
abbrev RawStk : Store → Nat → List Expr → List H → List Expr → Prop := _root_.ConLecheX86.Link.RawStk

/-- The fvars of a telescope at depth `d`: binder `m` is `fvar (d + m) _`. -/
abbrev FVsAt : Nat → List Expr → Prop := _root_.ConLecheX86.Link.FVsAt

end ConLecheX86.Link.StrictStated
