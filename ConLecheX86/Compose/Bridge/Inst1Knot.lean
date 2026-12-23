import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Prove.Walk.GoPBase
import ConLecheX86Text.Checker2
import ConLecheX86Text.F11G4_1
import ConLecheX86.M3a.Inst1Link
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open ConLecheX86.Prove.F11 (TierI)
open ConLecheX86.Model.Ind (IndCtx instantiate1Fast coreWalkFuel)

namespace ConLecheX86.Compose.Bridge.L38

/-! ## The model -/

theorem runStoreW_ofL {σ : Type} [IndCtx σ] {α : Type} {f : Store → Option (α × Store)} {s : σ} {a : α}
    {st' : Store} (hf : f (IndCtx.store s) = some (a, st')) :
    (ConLecheX86.Model.Ind.runStoreW f : ConLecheX86.Model.Ind.AM σ α) s = .ok (a, IndCtx.setStore s st') := by
  simp [ConLecheX86.Model.Ind.runStoreW, ConLecheX86.Model.Ind.getStore, ConLecheX86.Model.Ind.setStore, hf, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind]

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

/-! ## The target form at the whole view and the gap form -/

/-! ## The bridge at one reservation -/

/-! ## The bridge -/

/-! ## For the memo twin: `inst1_m`'s native contract gives `inst1NC`'s -/

end ConLecheX86.Compose.Bridge.L38
