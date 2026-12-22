import ConLecheX86.F2.Compose.Bridge.B20
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Iota.PartsOf (LLA)
open ConLecheX86.Compose.Bridge.B20 (runStoreW_of ent_of_eq)
open ConLecheX86.F2.Compose.Bridge.B20 (Ix liftV natC natU_meets)

namespace ConLecheX86.F2.Compose.Bridge.B20C
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-- **The to-form's model at the tier, at a cutoff `c`**: `liftLooseBVarsFast coreWalkFuel n c e` is
`liftLBW memoNever` on the state's store, the store replaced (B20's `lift_T` at `c`). -/
theorem lift_Tc (T : ConLecheX86.F2.Prove.F11.TierI) {σ : RState} {n c e r : Nat} {st' : Store}
    (h : liftLBWF2 memoNever σ.store n e c = some (r, st')) :
    @liftLooseBVarsFastF2 RState T.I coreWalkFuel n c e σ = .ok (r, { σ with store := st' }) := by
  have hf : liftLBWF2 memoNever (@IndCtx.store RState T.I σ) n e c = some (r, st') := by
    rw [T.store_eq]; exact h
  have hr := @runStoreW_of RState T.I _ (fun st => liftLBWF2 memoNever st n e c) σ r st' hf
  rw [T.setStore_eq] at hr
  exact hr

variable [XHost]

section Knot

variable {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Knot

section Bridges

open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk

end Bridges

end ConLecheX86.F2.Compose.Bridge.B20C
