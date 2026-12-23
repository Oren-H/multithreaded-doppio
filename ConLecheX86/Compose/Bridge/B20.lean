import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.Walk.LiftLooseCuts
import ConLecheX86.Prove.Walk.LiftGoMeets
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11
open ConLecheX86.Compose.Bridge (withArea meets_area freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.Compose.Bridge.RfvK (uC uC_meets keptOf keptOK_walk kept_walkLen kept_stamps decode_of_live
  live_of_decode)

namespace ConLecheX86.Compose.Bridge.B20

/-! ## The model at the tier -/

/-- A store function's run, from its answer. -/
theorem runStoreW_of {σ : Type} [IndCtx σ] {α : Type} {f : Store → Option (α × Store)} {s : σ} {a : α}
    {st' : Store} (hf : f (IndCtx.store s) = some (a, st')) :
    (runStoreW f : AM σ α) s = .ok (a, IndCtx.setStore s st') := by
  simp [runStoreW, getStore, setStore, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-! ## The view the native is taken at, and the union over the entry -/

variable [XHost]

/-! ## The knot side -/

omit [XHost] in
theorem ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl _

section Knot

variable (L : WholeLaws)

end Knot

end ConLecheX86.Compose.Bridge.B20
