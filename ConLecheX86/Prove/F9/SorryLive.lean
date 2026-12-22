import ConLecheX86.M4a.WkBase

namespace ConLecheX86.Prove.F9.Uc

open ConLecheX86.Model

/-- **`sorryAx`'s name is interned**: the view's `sorryAxName` slot is not `0` and points at a NAME node. -/
def SorryLive (st : Store) (wk : Wk) : Prop :=
  wk.get .sorryAxName ≠ 0 ∧ ∃ v, st.node? (wk.get .sorryAxName) = some (.n v)

end ConLecheX86.Prove.F9.Uc
