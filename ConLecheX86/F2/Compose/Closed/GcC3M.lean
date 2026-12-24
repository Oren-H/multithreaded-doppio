import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2
import ConLecheX86.F2.Compose.Placed3.Labels5
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.View
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.GcC3M

def HMeets [XHost] : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_nest_group k →
    ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
      (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T L 160).Meets 0 (Kraken.Labels.label! "ib_nest_group_ctors")

def HMono [XHost] : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd nd' : Nat},
    nd ≤ nd' → ∀ {l : Int64},
      (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T L nd).Meets 0 l →
      (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T L nd').Meets 0 l

theorem group_ctors_c3M {ro} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ro]
    (hmeets : HMeets) (hmono : HMono)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    {nd : Nat} (hnd : 160 ≤ nd)
    (hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
      (Kraken.Labels.label! "ib_nest_container"))
    (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL nd).Meets 0
      (Kraken.Labels.label! "ib_nest_group_ctors") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3l_F11_Nest_Code_IbNestGroup_code
  exact hmono _ EL hnd
    (hmeets (ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2.code_f2 ▸ hk)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL hnc hal)

end ConLecheX86.F2.Compose.Closed.GcC3M

/-! ## The axioms of what this file adds -/
