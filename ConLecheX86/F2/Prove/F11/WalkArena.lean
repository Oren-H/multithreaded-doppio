import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F11.WalkArena

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-- An expression node lies inside the arena: its units are units of `us`, and it is not unit 0. -/
theorem viewE_span {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + (Node.e v).units ≤ us.length := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  rw [har.len]
  exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans h2 hwf.top_le⟩

/-- The header unit of an expression node: its tag byte. -/
theorem viewE_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (us.getD h 0).toNat % 256 = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have := (har.node h ent he).1.tag
  rw [hn] at this
  simpa [fld, ConLecheX86.Prove.Store.toNat_hdrAtU] using this

/-- The fields of an expression node. -/
theorem viewE_fields {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK2 us h (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have := (har.node h ent he).2
  rwa [hn] at this

end ConLecheX86.F2.Prove.F11
