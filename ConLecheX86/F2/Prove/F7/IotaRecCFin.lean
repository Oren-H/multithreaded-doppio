import ConLecheX86.F2.Prove.F7.IotaRecC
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
import ConLecheX86.Prove.F7.IotaRecC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaRecCFin
open_if_ns ConLecheX86.Prove.F7.IotaRecCFin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec F2.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.F2.Prove.F7

section Assemble

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem r_okC {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {R : SepProp} {ra : Int64} {t : MachineData}
    (hD : ∀ g s, XD W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.ok g) := by
  intro s hp m hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  exact Runs.mono (hD g { s with dmem := m } ⟨h1, h2, h3, h4, h5, h6, h7, h8, hm⟩) (fun st h => Or.inl h)

theorem r_noneC {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {R : SepProp} {ra : Int64} {t : MachineData}
    (hN : ∀ g s, XN W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.none g) := by
  intro s hp m hm
  obtain ⟨h1, h2⟩ := hp
  exact Runs.mono (hN g { s with dmem := m } ⟨h1, h2, hm⟩) (fun st h => Or.inl h)

/-- Every region of `cutsC`, from the four inner ones and the runs from CD and none. -/
theorem regionsC {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {R : SepProp} {ra : Int64} {t : MachineData}
    (hleq : ∀ g i uL, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leq g i uL))
    (hleqend : ∀ g uL, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leqend g uL))
    (hpin : ∀ g j ps lvls pins, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.pin g j ps lvls pins))
    (hdeq : ∀ g cb cs Xc Yc, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.deq g cb cs Xc Yc))
    (hD : ∀ g s, XD W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t))
    (hN : ∀ g s, XN W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) :
    ∀ i, (cutsC W K n x R ra t).Region (Post W K n x R ra t) i
  | .leq g i uL => hleq g i uL
  | .leqend g uL => hleqend g uL
  | .pin g j ps lvls pins => hpin g j ps lvls pins
  | .deq g cb cs Xc Yc => hdeq g cb cs Xc Yc
  | .ok g => r_okC W K hD g
  | .none g => r_noneC W K hN g

/-- **Region C** for fixed call data: every `XC` state runs from `ccAddr k` to the contract's outcome, given the four
inner regions of `cutsC` and the runs from CD and none. -/
theorem runs_cc {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hleq : ∀ g i uL, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leq g i uL))
    (hleqend : ∀ g uL, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leqend g uL))
    (hpin : ∀ g j ps lvls pins, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.pin g j ps lvls pins))
    (hdeq : ∀ g cb cs Xc Yc, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.deq g cb cs Xc Yc))
    (hD : ∀ g s, XD W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t))
    (hN : ∀ g s, XN W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) :
    ∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t) :=
  fun g s hx => r_cc_try W K hk n x R ra t (regionsC W K hleq hleqend hpin hdeq hD hN) g s hx

/-- **Region C in the form `hC` of `iota_rec_meets_of_regions`**: the inner regions of `cutsC` for every call. -/
theorem hC_of_regions {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hleq : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g i uL, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leq g i uL))
    (hleqend : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g uL, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leqend g uL))
    (hpin : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g j ps lvls pins, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.pin g j ps lvls pins))
    (hdeq : ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      ∀ g cb cs Xc Yc, (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.deq g cb cs Xc Yc)) :
    ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData),
      (∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t)) →
      (∀ g s, XN W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) →
      ∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t) :=
  fun x R ra t hD hN =>
    runs_cc W K hk n x R ra t (hleq x R ra t) (hleqend x R ra t) (hpin x R ra t) (hdeq x R ra t) hD hN

end Assemble

end ConLecheX86.F2.Prove.F7.IotaRecCFin
