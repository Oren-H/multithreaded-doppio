import ConLecheX86.Compose.Bridge.B20
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.Walk.LiftLooseCuts
import ConLecheX86.Prove.Walk.LiftGoMeets
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.Walk.LiftLooseCuts
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.Compose.Bridge.Room

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B20
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.Compose.Bridge.B20

/-! ## The model at the tier -/

/-- **The to-form's model at the tier**: `liftLooseBVarsFast coreWalkFuel n 0 e` is `liftLBW memoNever` on the
state's store, the store replaced. -/
theorem lift_T (T : ConLecheX86.F2.Prove.F11.TierI) {σ : RState} {n e r : Nat} {st' : Store}
    (h : liftLBWF2 memoNever σ.store n e 0 = some (r, st')) :
    @liftLooseBVarsFastF2 RState T.I coreWalkFuel n 0 e σ = .ok (r, { σ with store := st' }) := by
  have hf : liftLBWF2 memoNever (@IndCtx.store RState T.I σ) n e 0 = some (r, st') := by
    rw [T.store_eq]; exact h
  have hr := @runStoreW_of RState T.I _ (fun st => liftLBWF2 memoNever st n e 0) σ r st' hf
  rw [T.setStore_eq] at hr
  exact hr

/-! ## The view the native is taken at, and the union over the entry -/

variable [XHost]

/-- **The tables view of `liftLooseC'` at a knot call** from the store `st0` with the other tables' image `vi0`. -/
abbrev liftV (vi0 : StoreTImg) (st0 : Store) : Tables2 :=
  ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0

/-- The index chosen at the entry: the other tables' image, the store, the reservation. -/
abbrev Ix : Type := StoreTImg × Store × Nat

/-- The native's contract at an index, with the stack area. -/
abbrev natC (mk : Nat) (i : Ix) :
    Contract (ConLecheX86.F2.Prove.Walk.LooseArgs (liftV i.1 i.2.1) × BitVec 64) :=
  ConLecheX86.Compose.Bridge.withArea
    (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC' (liftV i.1 i.2.1) mk i.2.2) (i.2.2 + 16)

theorem natU_meets {mk : Nat} {entry : Int64}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC' (liftV vi0 st0) mk dd).Meets (dd + 16) entry) :
    (ConLecheX86.Compose.Bridge.RfvK.uC (natC mk)).Meets 0 entry :=
  ConLecheX86.Compose.Bridge.RfvK.uC_meets fun i => ConLecheX86.Compose.Bridge.meets_area (h i.1 i.2.1 i.2.2)

/-! ## The knot side -/

section Knot

variable {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Knot

end ConLecheX86.F2.Compose.Bridge.B20
