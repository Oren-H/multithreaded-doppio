import ConLecheX86.M1.LinkRestrict
import ConLecheX86.Prove.F11.BelowKeep.Base

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.RetopEntry

open ConLecheX86.Model (Store Handle)

/-- **The retop's own keep set**: the handles strictly below the store's top. -/
abbrev below (st : Store) : Handle → Bool := fun h => decide (h < st.top)

/-- **Nothing survives the retop at or above the old top.** Stronger than the field, which also assumes the
handle is below the scratch base; that assumption is not needed. -/
theorem z_empty_of_top {st : Store} {t c : Nat} {h : Handle} (hh : st.top ≤ h) :
    (st.restrict (below st) t c).nodes[h]? = none :=
  ConLecheX86.Link.restrict_nodes_off (decide_eq_false (Nat.not_lt.mpr hh))

/-- **`z_empty`'s own shape**, with `st.top` for the promotion top and `t` for the scratch base. -/
theorem z_empty_entry (st : Store) (t c : Nat) :
    ∀ h : Handle, st.top ≤ h → h < t → (st.restrict (below st) t c).nodes[h]? = none :=
  fun _ hh _ => z_empty_of_top hh

/-- **The retop's top is the word it was given.** -/
theorem top_retop (st : Store) (t c : Nat) : (st.restrict (below st) t c).top = t := rfl

/-- **`sb_top`'s own shape**: with `t` the scratch base, the retop puts the top exactly there, so the field's
`≤` holds by reflexivity. -/
theorem sb_top_entry (st : Store) (t c : Nat) : t ≤ (st.restrict (below st) t c).top :=
  Nat.le_of_eq (top_retop st t c).symm

end ConLecheX86.Prove.Cap16.RetopEntry
