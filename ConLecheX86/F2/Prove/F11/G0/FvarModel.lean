import ConLecheX86.Prove.F11.G0.FvarModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLeche ConLecheX86.Prove.Store

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.G0.Fvar
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

/-- **Bit 8 of the header unit is F_FVAR** (`HdrOK.fv`), at an expression node of the arena. -/
theorem fvbit_iff {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (hdrAt us h) 8 1 = 1 ↔ st.hasFV h = true := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have hfv := (har.node h ent he).1.fv
  have hd : st.hdrD h = ent.hdr := by unfold Store.hdrD Store.hdr?; rw [he]; rfl
  rw [ConLecheX86.Prove.F11.G0.Fvar.hasFV_eq, hd, hfv]

end ConLecheX86.F2.Prove.F11.G0.Fvar
