import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable (T : TierI) [XHost] (L : F2.Prove.F11.Leaf.EnvLink T.V)

/-- **`ib_rule_reads`**. -/
abbrev ruleReadsK (nd : Nat) : Contract (IArgs T RR) := ruleReadsC T L nd

abbrev iotaPartsOfK (nd : Nat) : Contract (IArgs T PO) := iotaPartsOfC T nd

abbrev iotaPartsAtK (nd : Nat) : Contract (IArgs T PA) := iotaPartsAtL T L nd

abbrev iotaPartsRelK (nd : Nat) : Contract (IArgs T PR) := iotaPartsRelC T L nd

/-! ## The model's runs -/

section Runs

variable {fe : EnvV} {cv : CValH} {mI rP i : Nat} {rl : RecRuleH}

theorem rr_of_none {r : IotaRec} {σ σ1 : RState}
    (h1 : (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) σ = .ok (none, σ1)) :
    (@ruleReadsF2 RState T.I fe cv (some r) mI rP i rl) σ = .ok (false, σ1) := by
  show (do
    match ← (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) with
    | none => pure false
    | some p' =>
      match ← @EnvV.find? RState T.I fe rl.ctor with
      | some (.ctorInfo cvj cnP _ _) =>
        match ← (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) with
        | some (p, pd) => (@iotaPartsRelF2 RState T.I fe cnP cv rl p' p pd)
        | none => pure false
      | _ => pure false : RM Bool) σ = _
  rw [RM.bind_ok h1]; rfl

theorem rr_find {r : IotaRec} {p' : IIotaParts} {σ σ1 : RState}
    (h1 : (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) σ = .ok (some p', σ1)) :
    (@ruleReadsF2 RState T.I fe cv (some r) mI rP i rl) σ =
      (match fe.findV σ1.store rl.ctor with
        | some (.ctorInfo cvj cnP _ _) => (do
          match ← (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) with
          | some (p, pd) => (@iotaPartsRelF2 RState T.I fe cnP cv rl p' p pd)
          | none => pure false : RM Bool)
        | _ => (pure false : RM Bool)) σ1 := by
  show (do
    match ← (@iotaPartsOfAtF2 RState T.I r rP (mI - rP) i rl) with
    | none => pure false
    | some p' =>
      match ← @EnvV.find? RState T.I fe rl.ctor with
      | some (.ctorInfo cvj cnP _ _) =>
        match ← (@iotaPartsAtF2 RState T.I cvj cnP mI rP rl) with
        | some (p, pd) => (@iotaPartsRelF2 RState T.I fe cnP cv rl p' p pd)
        | none => pure false
      | _ => pure false : RM Bool) σ = _
  rw [RM.bind_ok h1]
  have e : ∀ (f : Option CInfoH → RM Bool),
      (@EnvV.find? RState T.I fe rl.ctor >>= f) σ1 = f (fe.findV σ1.store rl.ctor) σ1 := by
    intro f
    show f (fe.findV (@IndCtx.store RState T.I σ1) rl.ctor) σ1 = _
    rw [T.store_eq]
  exact e _

end Runs

end ConLecheX86.F2.Prove.F11.Iota
