import ConLecheX86.Prove.F11.DgenLiveQ
import ConLecheX86.Prove.F11.G4.Part144.CbcEntryModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.Part144.EntryModel

namespace ConLecheX86.Prove.F11.SlotLive259

set_option autoImplicit false

/-! ## The minors' names, at any state with a law -/

section Generic

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- Every minor of the slot list has a constructor name that decodes. -/
def MinorsOK (st : Store) (slots : List Ind.ClassSlot) : Prop :=
  ∀ c cn ihs, Ind.ClassSlot.minor c cn ihs ∈ slots → (Store.decodeN st cn).isSome

theorem decodeN_isSome_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hd : (Store.decodeN st h).isSome) : (Store.decodeN st' h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeN_ext hx hn]; rfl

theorem MinorsOK.ext {st st' : Store} (hx : Store.Ext st st') {slots : List Ind.ClassSlot}
    (h : MinorsOK st slots) : MinorsOK st' slots :=
  fun c cn ihs hm => decodeN_isSome_ext hx (h c cn ihs hm)

end Generic

/-! ## At a tier: every slot is `SlotLive` -/

end ConLecheX86.Prove.F11.SlotLive259
