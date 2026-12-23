import ConLecheX86.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.Prove.F11.DgenSpine
import ConLecheX86.Prove.F11.DgenMajors

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.ClassReadRoom

variable {σ : Type} [IndCtx σ] [IndLaw σ]

open ConLecheX86.Prove.F11.G4.Part144.EntryModel (classReadSlot_ok_w90)

/-- The decoded type of a live handle of a well-formed store. -/
theorem decode_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) :
    ∃ E, st.decodeE h = some E := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact Option.isSome_iff_exists.1 (decodeE_isSome_of_view hwf hv)

end ConLecheX86.Prove.F11.Drv.ClassReadRoom
