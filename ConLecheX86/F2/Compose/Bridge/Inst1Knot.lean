import ConLecheX86.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.F2.Prove.Walk.GoNBase
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.M3a.Inst1Link
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11 (TierI)
open ConLecheX86.Model.Ind (IndCtx instantiate1FastF2 coreWalkFuel)

namespace ConLecheX86.F2.Compose.Bridge.L38
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.L38

/-! ## The model -/

/-- **The model link**: M4b's `instantiate1Fast` at a context whose store and setStore are `RState`'s computes
M3a's `inst1W` on the store. -/
theorem model_ok (I : IndCtx RState) (hIs : ∀ s, I.store s = s.store)
    (hIset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {e v d r : Handle} {st' : Store}
    (h : inst1WF2 σ.store e v d = some (r, st')) :
    @instantiate1FastF2 RState I coreWalkFuel e v d σ = .ok (r, { σ with store := st' }) := by
  letI : IndCtx RState := I
  have h' : (fun st => inst1WF2 st e v d) (IndCtx.store σ) = some (r, st') := by
    show inst1WF2 (I.store σ) e v d = some (r, st')
    rw [hIs]; exact h
  have hr := runStoreW_ofL (σ := RState) (f := fun st => inst1WF2 st e v d) (s := σ) h'
  rw [show IndCtx.setStore σ st' = { σ with store := st' } from hIset σ st'] at hr
  exact hr

/-! ## Handles -/

variable [XHost]

/-! ## The target form at the whole view and the gap form -/

/-- **THE GAP as a form**: the knot form `c` with the entry fact that the state block's scratch words
(`S + 448` .. `S + 467`, the walk's argument word at `S + 464` and its top `S + 468`) do not wrap past `2^64`
(the native contract's `r14 + 468 < 2^64`, which no part of the knot form or the whole view carries). -/
def withSFit {V : ConLecheX86.F2.Prove.F7.KView} {α : Type} (c : Contract (ConLecheX86.F2.Prove.F7.KArgs V α)) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs V α) :=
  { c with args := fun a t => c.args a t ∧ a.S.toNat + 468 < 2 ^ 64 }

/-- The scratch words that `inst1` writes, as the whole view
holds them, and the kept memo table's cells, which the call takes at the memo view `imT`. -/
abbrev irW (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 3840#64) ↦₆₄ k.irK48) ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells S k.mem

/-! ## The bridge at one reservation -/

/-! ## The bridge -/

/-! ## For the memo twin: `inst1_m`'s native contract gives `inst1NC`'s -/

/-- **`Inst1M.inst1C` met gives `Inst1N.inst1NC` met** at the same reservation and label (`inst1NC` asks more of
its arguments, `Inst1N.inst1NC_args_inst1C`, and is otherwise the same contract), so `inst1I_of_native` serves the
memo `inst1_m` too. -/
theorem inst1NC_meets_of_inst1C {V : Tables2} {dm dd d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C V dm dd).Meets d e) :
    (ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC V dm dd).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall (ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC_args_inst1C hargs) hacc hstk

end ConLecheX86.F2.Compose.Bridge.L38
