import ConLecheX86.F2.Prove.F11.G4T.MajorOfEntry
import ConLecheX86.F2.Prove.F11.G4T.MajorOfCmp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

theorem major_of_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hout : OutsideRegion T L nd) (hmk : MemokRegion T L nd) :
    (majorOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal16, hdf, _⟩ := hcall
  exact (cuts T L nd x R ra t).runs_label
    (fun
      | .entry => r_entry T L hk nd hnd hal hsl hsf x R ra t
      | .find g => r_find T L hk nd hnd x R ra t g
      | .outside g => fun s hp m hm =>
          Runs.mono (hout x R ra t g { s with dmem := m } hp hm) fun _ h => Or.inl h
      | .cmp g j vs => r_cmp T L hk nd hnd x R ra t g j vs
      | .memok g j vs => fun s hp m hm =>
          Runs.mono (hmk x R ra t g j vs { s with dmem := m } hp hm) fun _ h => Or.inl h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal16, hargs, hacc⟩ hmem

theorem major_of_meets_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_of k)
    (nd : Nat) (hnd : 112 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hout : OutsideRegion T L nd) (hmk : MemokRegion T L nd) :
    (majorOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of") :=
  major_of_meets_code T L (code_eq_text ▸ hk) nd hnd hal hsl hsf hout hmk

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
