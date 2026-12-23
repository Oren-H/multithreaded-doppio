import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Walk.AbsC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.M3a.AbstractLink
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open ConLecheX86.Compose.Bridge (withArea meets_area freshT wTg dwT FreshFrom storeStep_of_fresh)

namespace ConLecheX86.Compose.Bridge.AbsKnot

/-! ## The model and handles -/

/-- The model's `Red.runW f` runs `.ok` with `f`'s answer, the state's store replaced (`MakerK.runW_of`'s proof). -/
theorem runW_ofA {f : Store → Option (Handle × Store)} {σ : RState} {h : Handle} {st' : Store}
    (hf : f σ.store = some (h, st')) : Red.runW f σ = .ok (h, { σ with store := st' }) := by
  simp [Red.runW, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
    StateT.set, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem decode_of_liveA {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

theorem live_of_decodeA {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  show (st.viewE? h).isSome = true
  rw [hv]; rfl

/-! ## The kept image -/

variable [XHost]

/-! ## `abs_range` -/

/-! ## `abs1` -/

end ConLecheX86.Compose.Bridge.AbsKnot
