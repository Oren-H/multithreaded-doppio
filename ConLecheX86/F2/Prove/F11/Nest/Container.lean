import ConLecheX86.F2.Prove.F11.Nest.ContainerEntry
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCounts
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.Nest.ContainerCuts
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopFound
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopLemmas
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopStrip
import ConLecheX86.F2.Prove.F11.Nest.ContainerModel
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EnvFindI
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

variable [XHost]

theorem nc_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code k) (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hty : TierTypes T) (hnm : TierNames T)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T L 80 x R ra t).runs_label
    (fun | .entry => r_entry T L hk 80 (Nat.le_refl _) hef hal x R ra t
         | .loop d g => r_loop T L hk 80 (Nat.le_refl _) hty hnm hef hsb hsl x R ra t d g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

/-- **`ib_nest_container` meets `nestContainerC T L 80`** (the statement of `Stated.ib_nest_container_meets`). -/
theorem ib_nest_container_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code k) (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView)
    (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hty : TierTypes T)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container") :=
  nc_meets_code hk T L hty (tierNames_of hT) hef hal hsb hsl

end ConLecheX86.F2.Prove.F11.Nest.Proof
