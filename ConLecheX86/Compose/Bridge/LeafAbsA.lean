import ConLecheX86.Prove.Walk.AbsC
import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Compose.Bridge.MakerKFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.Inst1
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.M3a.AbstractLink
import ConLecheX86.M3a.IotaRecLink
import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import X86WP.Tactic
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.LeafAbsA

variable [XHost]

/-! ## The view the native contract is taken at -/

omit [XHost] in
/-- A live expression handle decodes (under `WF`). -/
theorem liveE_decodes {st : Store} {u : Handle} (hwf : st.WF) (hl : LiveE st u) :
    (st.decodeE u).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? u).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-! ## The knot form with the entry state and the reservation pinned -/

end ConLecheX86.Compose.Bridge.LeafAbsA
