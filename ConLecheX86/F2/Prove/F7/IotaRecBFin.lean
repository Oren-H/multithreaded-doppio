import ConLecheX86.F2.Prove.F7.IotaRecB
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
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
import ConLecheX86.Prove.F7.IotaRecB

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaRecBFin
open_if_ns ConLecheX86.Prove.F7.IotaRecBFin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec ConLecheX86.F2.Prove.F7.IotaRecB
open_if_ns ConLecheX86.F2.Prove.F7

section Assemble

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- Every region of `cutsB`, from the five. -/
theorem regionsB {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {R : SepProp} {ra : Int64} {t : MachineData}
    (hnocert : ∀ g, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.nocert g))
    (hcase3 : ∀ g, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.case3 g))
    (hlp : ∀ g i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.lp g i))
    (hcp : ∀ g i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i))
    (hsub : ∀ g ps i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.sub g ps i)) :
    ∀ i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) i
  | .nocert g => hnocert g
  | .case3 g => hcase3 g
  | .lp g i => hlp g i
  | .cp g i => hcp g i
  | .sub g ps i => hsub g ps i

/-- **Region B** for fixed call data: every `XB` state runs from `iota_rec__nocert` to the contract's outcome,
given the five regions of `cutsB`. -/
theorem runs_cb (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hnocert : ∀ g, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.nocert g))
    (hcase3 : ∀ g, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.case3 g))
    (hlp : ∀ g i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.lp g i))
    (hcp : ∀ g i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i))
    (hsub : ∀ g ps i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.sub g ps i)) :
    ∀ g s, XB W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__nocert") s (Post W K n x R ra t) := by
  intro g s hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := hx
  refine (cutsB W K n x R ra t).runs_label (regionsB W K hnocert hcase3 hlp hcp hsub) (.nocert g) rfl ?_ hm
  first
    | exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    | exact ⟨h1, h2, h3, h4, h6, h7, h8, h9, h5.2⟩

/-- **Region B in the form `hB` of `iota_rec_meets_of_regions`**: the five regions of `cutsB` for every call, each
given the runs from CC, CD and none (region B's exits). -/
theorem hB_of_regions {k : Nat} (n : Nat)
    (hnocert : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.nocert g))
    (hcase3 : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.case3 g))
    (hlp : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.lp g i))
    (hcp : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i))
    (hsub : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g ps i, (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.sub g ps i)) :
    ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t)) →
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g s, XB W K n x R ra t g s →
        Runs (Kraken.Labels.label! "iota_rec__nocert") s (Post W K n x R ra t) :=
  fun x R ra t hC hD hN =>
    runs_cb W K n x R ra t (hnocert x R ra t hC hD hN) (hcase3 x R ra t hC hD hN) (hlp x R ra t hC hD hN)
      (hcp x R ra t hC hD hN) (hsub x R ra t hC hD hN)

end Assemble

end ConLecheX86.F2.Prove.F7.IotaRecBFin
