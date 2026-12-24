import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.Walk.InstRevStable
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.M3a.RedLink
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.M3a.Shared
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept ConLecheX86.Prove.F7 ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Bridge.InstListIKnot

/-! ## Cells and handles -/

/-- The two copies of `↦₃₂*` (`X86WP.Heap`'s, the store's) are the same cells (`CrC.words32_eq`). -/
theorem words32_eq (a : BitVec 64) (hs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a hs = ConLecheX86.Prove.Store.pointsToWords32 a hs := by
  induction hs generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [X86WP.Heap.pointsToWords32, ConLecheX86.Prove.Store.pointsToWords32, ih]

/-- A live expression handle decodes. -/
theorem dec_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

variable [XHost]

/-! ## The form at one reservation -/

/-! ## The bridge -/

end ConLecheX86.Compose.Bridge.InstListIKnot
