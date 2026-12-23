import X86WP.Mech.Conseq
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.M3a.Inst1Link
import ConLecheX86.M3a.RedLink
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept

namespace ConLecheX86.Compose.Bridge.L18

/-! ## Handles -/

/-- A live expression handle decodes. -/
theorem dec_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-- A decoding handle is live. -/
theorem live_of_dec {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : LiveE st h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hd
  unfold LiveE; rw [hv]; rfl

variable [XHost]

/-! ## The gap form and the form at one reservation -/

/-! ## The bridge at one reservation -/

/-! ## The bridge -/

end ConLecheX86.Compose.Bridge.L18
