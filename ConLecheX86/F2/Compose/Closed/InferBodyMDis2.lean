import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.InferBodyM
import ConLecheX86.F2.Compose.Closed.InferBodyMDis
import ConLecheX86.F2.Compose.Supply.SuppliesM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F7.Infer.GuardTop
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed cNeed_slack)

namespace ConLecheX86.F2.Compose.Closed.InferBodyMDis2

open ConLecheX86.F2.Compose.Closed.InferBodyM (C3 RO KVm)

variable {V : ConLecheX86.F2.Compose.Views}

theorem hbi_c3 : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
    (Kraken.Labels.label! "has_loose_bvar_in") := by
  intro _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar
  exact ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets hk (ConLecheX86.F2.Prove.F5.HLB.goMC_meets hk)

theorem hbv_c3 : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0
    (Kraken.Labels.label! "has_loose_bvar") := by
  intro _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar
  exact ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_meets hk (ConLecheX86.F2.Prove.F5.HLB.goMC_meets hk)

end ConLecheX86.F2.Compose.Closed.InferBodyMDis2
