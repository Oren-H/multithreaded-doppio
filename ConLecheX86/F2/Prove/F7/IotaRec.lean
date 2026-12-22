import ConLecheX86.F2.Prove.F7.IotaRecD
import ConLecheX86.F2.Prove.F7.IotaRecBFin
import ConLecheX86.F2.Prove.F7.IotaRecCFin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaRecD
import ConLecheX86.Prove.F7.IotaRecB
import ConLecheX86.Prove.F7.IotaRecC

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

section Compose

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`iota_rec` meets `iotaRecC` from its regions.** For the code of `iota_rec` placed at `k`: if region A
(the entry state `Entry .. t t` to CB and none, the form of `IotaRecA.regionA`), region B (CB to CC, CD, none) and region C (CC to CD and none) hold in the base's form,
and the code at `rule_body_at` and `inst_rev_range_m` meets their contracts, then `iota_rec` meets `iotaRecC W K n`
(region D is `IotaRecD.runs_ok` and `IotaRecD.runs_none`). -/
theorem iota_rec_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.iota_rec k) (n : Nat)
    (nd : Nat) (hnd : nd ≤ 65536)
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (hA : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XB W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__nocert") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      Entry W K n x R ra t t → Runs (Kraken.Labels.label! "iota_rec") t (Post W K n x R ra t))
    (hB : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g s, XB W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__nocert") s (Post W K n x R ra t))
    (hC : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) :
    (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec") := by
  have hk' : XInfixAt code k := code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [iotaRecC, rmCX, rmC, iotaRecSig, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  have hD := IotaRecD.runs_ok W K hk' n nd hnd hrba hirr x R ra t
  have hN := IotaRecD.runs_none W K hk' n nd hnd hrba hirr x R ra t
  have hC' := hC x R ra t hD hN
  have hB' := hB x R ra t hC' hD hN
  exact hA x R ra t hB' hN
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hmem⟩

/-- **`iota_rec` meets `iotaRecC` from region A and the cut regions of B and C.** As
`iota_rec_meets_of_regions`, with region B given by the five regions of `cutsB` (each given the runs from CC, CD
and none) and region C by the four inner regions of `cutsC`. -/
theorem iota_rec_meets_of_cuts {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.iota_rec k) (n : Nat)
    (nd : Nat) (hnd : nd ≤ 65536)
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (hA : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XB W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__nocert") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      Entry W K n x R ra t t → Runs (Kraken.Labels.label! "iota_rec") t (Post W K n x R ra t))
    (hnocert : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g, (IotaRecB.cutsB W K n x R ra t).Region (Post W K n x R ra t) (.nocert g))
    (hcase3 : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g, (IotaRecB.cutsB W K n x R ra t).Region (Post W K n x R ra t) (.case3 g))
    (hlp : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g i, (IotaRecB.cutsB W K n x R ra t).Region (Post W K n x R ra t) (.lp g i))
    (hcp : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g i, (IotaRecB.cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i))
    (hsub : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g ps i, (IotaRecB.cutsB W K n x R ra t).Region (Post W K n x R ra t) (.sub g ps i))
    (hleq : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g i uL, (RC.cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leq g i uL))
    (hleqend : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g uL, (RC.cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leqend g uL))
    (hpin : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g j ps lvls pins, (RC.cutsC W K n x R ra t).Region (Post W K n x R ra t) (.pin g j ps lvls pins))
    (hdeq : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g cb cs Xc Yc, (RC.cutsC W K n x R ra t).Region (Post W K n x R ra t) (.deq g cb cs Xc Yc)) :
    (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec") :=
  iota_rec_meets_of_regions W K hk n nd hnd hirr hrba hA
    (IotaRecBFin.hB_of_regions W K n hnocert hcase3 hlp hcp hsub)
    (IotaRecCFin.hC_of_regions W K (code_eq_text ▸ hk) n hleq hleqend hpin hdeq)

end Compose

end ConLecheX86.F2.Prove.F7.IotaRec
