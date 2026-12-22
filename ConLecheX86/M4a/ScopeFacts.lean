module

public import ConLecheX86.M3a.ScopeLink
public import ConLecheX86.M3k.Core

@[expose] public section

namespace ConLecheX86.Link.ScopeFacts

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- **The handle-level scope test answered `true` gives the knot's scope premise.** -/
theorem wscoped_of_wscopedBW {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat}
    (hd : st.decodeE h = some E) (hb : wscopedBW st d h = some true) : Expr.WScoped d E := by
  rw [wscopedBW_spec hwf E d h hd] at hb
  exact Expr.WScoped.of_wscopedB (Option.some.inj hb)

/-- **A handle with no free variable is scoped at every depth** (the declaration arms' form). -/
theorem wscoped_of_hasFV {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat}
    (hd : st.decodeE h = some E) (hf : st.hasFV h = false) : Expr.WScoped d E :=
  Expr.WScoped.of_not_hasFvar (by rw [← hasFV_spec hwf hd]; exact hf)

end ConLecheX86.Link.ScopeFacts
