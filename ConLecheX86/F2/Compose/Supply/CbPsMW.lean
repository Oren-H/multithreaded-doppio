import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.FACopyFA
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.F2.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.Drv.PassSizeQProof
import ConLecheX86.F2.Prove.F11.Drv.PassCtorSizeQProof

import ConLecheX86.F2.Compose.PartExtTop.TheTier
import ConLecheX86.F2.Compose.Supply.CbProdMPs
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Supply.CbProdM (passLaws_tierOfM)

namespace ConLecheX86.F2.Compose.Supply.CbPsMW

/-- **`h_ps` at the map**, the callee `f_ib_block_nest_ctx` at `WholeLaws V.L2`. -/
theorem cb_psM_w [XHost] {code ro : Program} [HostOf code ro] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {V : ConLecheX86.F2.Compose.Views}
    (keepsExtTop_theTier : ∀ {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.KeepsExtTop (ConLecheX86.F2.Compose.Tier.theTierR L))
    (ib_check_block_pass_meets_TailPL : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_pass k →
      ∀ (nd ni nc nn nk np ns na : Nat),
      (48 + ni ≤ nd ∧ 64 + (96 + nc) ≤ nd ∧ 48 + nn ≤ nd ∧ nk + 144 ≤ nd ∧ 48 + np ≤ nd ∧ ns + 112 ≤ nd ∧
        na ≤ nd) →
      ∀ (FA : FlagsView), FACopy FA → ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
      (ConLecheX86.F2.Prove.F11.Drv.ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds") →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC T nc).Meets 0 (Kraken.Labels.label! "ib_check_ctors") →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T FA nn).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx") →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC T L nk).Meets 0 (Kraken.Labels.label! "ib_check_block_classes") →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T np).Meets 0 (Kraken.Labels.label! "ib_check_positivity") →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L ns).Meets 0 (Kraken.Labels.label! "ib_class_seeds") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds") →
      (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") →
      (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (∀ (a : ConLecheX86.F2.Prove.F11.IArgs T PassA) (t : MachineData),
        ConLecheX86.F2.Prove.F11.Drv.Pass.PassSizeQ T FA nd a t) →
      (∀ (a : ConLecheX86.F2.Prove.F11.IArgs T PassA) (t : MachineData),
        ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t) →
      ConLecheX86.F2.Prove.F11.Drv.PassLaws T →
      (ConLecheX86.F2.Prove.F11.Drv.passICE T L (PassRecG FA) TailPL (PassPS FA) nd).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass"))
    (t_cbp : ConLecheX86.Text.F2.fn.ib_check_block_pass <:+: code)
    (t_ci : ConLecheX86.Text.F2.fn.ib_check_inds <:+: code)
    (t_ct : ConLecheX86.Text.F2.fn.ib_check_ctors <:+: code)
    (t_nx : ConLecheX86.Text.F2.fn.ib_block_nest_ctx <:+: code)
    (t_po : ConLecheX86.Text.F2.fn.ib_check_positivity <:+: code)
    (t_cs : ConLecheX86.Text.F2.fn.ib_class_seeds <:+: code)
    (t_tb : ConLecheX86.Text.F2.fn.ib_nest_state <:+: code)
    (t_al : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (f_ib_check_inds : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_inds k →
      ∀ (nd nt ng nw na nc nm np : Nat),
      (nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd → 72 + nd ≤ ConLecheX86.Prove.F7.cStackSlack →
      (ConLecheX86.F2.Prove.F11.Drv.ciIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_check_inds"))
    (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors"))
    (f_ib_block_nest_ctx : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k →
      ∀ {Lw : ConLecheX86.F2.Prove.View.WholeLaws V.L2},
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ nd : Nat, 128 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_block_nest_ctx"))
    (f_ib_check_positivity : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
      T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
      ∀ nd : Nat, 192 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (f_ib_class_seeds : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_class_seeds k → ∀ (nd : Nat), 48 ≤ nd →
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      (∀ S B x, X86WP.Heap.SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells T.V S B x)) →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (f_ib_nest_tbl : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k →
      (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
    (f_ib_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (h_cbcX : ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (nd : Nat), 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
        (Kraken.Labels.label! "ib_check_block_classes"))
    (h_nsK : (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_seeds")) :
    ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
      W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K →
      I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I →
      ∀ np : Nat, 656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
        TailPL (PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass") := by
  intro W K I hI hN hW hK hIt np h656 hcc
  subst hW hK hIt
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_cbp
  obtain ⟨_, hk_ci⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_ci
  obtain ⟨_, hk_ct⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_ct
  obtain ⟨_, hk_nx⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_nx
  obtain ⟨_, hk_po⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_po
  obtain ⟨_, hk_cs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_cs
  obtain ⟨_, hk_tb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_tb
  obtain ⟨_, hk_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_al
  have hrT : ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN =
      ConLecheX86.F2.Compose.TierM.tierOfMR M V := rfl
  have hV : (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN).V =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL := by
    rw [hrT]; exact ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  have hslack : 72 + ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ ConLecheX86.Prove.F7.cStackSlack := by
    show 72 + (48 + 2048) ≤ 1048576
    decide
  have hci : (ConLecheX86.F2.Prove.F11.Drv.ciIC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN)
      ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView ConLecheX86.F2.Prove.F9.Arms.ccvNeed).Meets 0 (Kraken.Labels.label! "ib_check_inds") := by
    rw [hrT]
    exact f_ib_check_inds hk_ci ConLecheX86.F2.Prove.F9.Arms.ccvNeed 0 0 0 0 0 0 0
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      (Nat.le_refl _) hslack
  have hct : (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN)
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed).Meets 0 (Kraken.Labels.label! "ib_check_ctors") := by
    rw [hrT]
    exact f_ib_check_ctors hk_ct ConLecheX86.F2.Prove.F9.Arms.ccvNeed (Nat.le_refl _)
  have hns : (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN)).Meets 0
      (Kraken.Labels.label! "ib_nest_seeds") := by
    rw [hrT]
    exact h_nsK
  have hL : ConLecheX86.F2.Prove.F11.Drv.PassLaws (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) := by
    rw [hrT]
    exact passLaws_tierOfM keepsExtTop_theTier M V
  have hcl : (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) (432 + 96)).Meets 0
      (Kraken.Labels.label! "ib_check_block_classes") :=
    h_cbcX (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) 432 (Nat.le_refl _)
  have hnx : (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 128).Meets 0
      (Kraken.Labels.label! "ib_block_nest_ctx") :=
    f_ib_block_nest_ctx (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) hk_nx (Lw := V.WL) hV 128 (Nat.le_refl _)
  have hpo : (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) 192).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") :=
    f_ib_check_positivity (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) hrT hk_po 192 (Nat.le_refl _)
  have hcs : (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) 48).Meets 0
      (Kraken.Labels.label! "ib_class_seeds") :=
    f_ib_class_seeds (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) hk_cs 48 (Nat.le_refl _) hV hN
  have htb : (ConLecheX86.F2.Prove.F11.NestSt.tblKC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN)).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") :=
    f_ib_nest_tbl (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) hk_tb
  have hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) 0).Meets 0 (Kraken.Labels.label! "ib_alloc") :=
    ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) 0 (f_ib_alloc hk_al)
  have hle : 48 + ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ np ∧ 64 + (96 + ConLecheX86.F2.Prove.F9.Arms.ccvNeed) ≤ np ∧
      48 + 128 ≤ np ∧ (432 + 96) + 144 ≤ np ∧ 48 + 192 ≤ np ∧ 48 + 112 ≤ np ∧ 0 ≤ np := by
    have hcv : ConLecheX86.F2.Prove.F9.Arms.ccvNeed = 2096 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  exact ib_check_block_pass_meets_TailPL (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) hk np ConLecheX86.F2.Prove.F9.Arms.ccvNeed
    ConLecheX86.F2.Prove.F9.Arms.ccvNeed 128 (432 + 96) 192 48 0 hle
    ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView faCopy_faView (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    hci hct hnx hcl hpo hcs hns htb hal
    (fun a t => ConLecheX86.F2.Prove.F11.Drv.Pass.passSizeQ' (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView np a t)
    (fun a t => ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorSizeQ' (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN) ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView np a t)
    hL

/-- **The same, closed in `keepsExtTop_theTier`**. -/
theorem cb_psM_w_closed [XHost] {code ro : Program} [HostOf code ro] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {V : ConLecheX86.F2.Compose.Views}
    (ib_check_block_pass_meets_TailPL : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_pass k →
      ∀ (nd ni nc nn nk np ns na : Nat),
      (48 + ni ≤ nd ∧ 64 + (96 + nc) ≤ nd ∧ 48 + nn ≤ nd ∧ nk + 144 ≤ nd ∧ 48 + np ≤ nd ∧ ns + 112 ≤ nd ∧
        na ≤ nd) →
      ∀ (FA : FlagsView), FACopy FA → ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
      (ConLecheX86.F2.Prove.F11.Drv.ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds") →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC T nc).Meets 0 (Kraken.Labels.label! "ib_check_ctors") →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T FA nn).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx") →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC T L nk).Meets 0 (Kraken.Labels.label! "ib_check_block_classes") →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T np).Meets 0 (Kraken.Labels.label! "ib_check_positivity") →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L ns).Meets 0 (Kraken.Labels.label! "ib_class_seeds") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds") →
      (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") →
      (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (∀ (a : ConLecheX86.F2.Prove.F11.IArgs T PassA) (t : MachineData),
        ConLecheX86.F2.Prove.F11.Drv.Pass.PassSizeQ T FA nd a t) →
      (∀ (a : ConLecheX86.F2.Prove.F11.IArgs T PassA) (t : MachineData),
        ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t) →
      ConLecheX86.F2.Prove.F11.Drv.PassLaws T →
      (ConLecheX86.F2.Prove.F11.Drv.passICE T L (PassRecG FA) TailPL (PassPS FA) nd).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass"))
    (t_cbp : ConLecheX86.Text.F2.fn.ib_check_block_pass <:+: code)
    (t_ci : ConLecheX86.Text.F2.fn.ib_check_inds <:+: code)
    (t_ct : ConLecheX86.Text.F2.fn.ib_check_ctors <:+: code)
    (t_nx : ConLecheX86.Text.F2.fn.ib_block_nest_ctx <:+: code)
    (t_po : ConLecheX86.Text.F2.fn.ib_check_positivity <:+: code)
    (t_cs : ConLecheX86.Text.F2.fn.ib_class_seeds <:+: code)
    (t_tb : ConLecheX86.Text.F2.fn.ib_nest_state <:+: code)
    (t_al : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (f_ib_check_inds : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_inds k →
      ∀ (nd nt ng nw na nc nm np : Nat),
      (nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd → 72 + nd ≤ ConLecheX86.Prove.F7.cStackSlack →
      (ConLecheX86.F2.Prove.F11.Drv.ciIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_check_inds"))
    (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors"))
    (f_ib_block_nest_ctx : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k →
      ∀ {Lw : ConLecheX86.F2.Prove.View.WholeLaws V.L2},
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ nd : Nat, 128 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_block_nest_ctx"))
    (f_ib_check_positivity : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
      T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
      ∀ nd : Nat, 192 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (f_ib_class_seeds : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_class_seeds k → ∀ (nd : Nat), 48 ≤ nd →
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      (∀ S B x, X86WP.Heap.SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells T.V S B x)) →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (f_ib_nest_tbl : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k →
      (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
    (f_ib_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (h_cbcX : ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (nd : Nat), 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
        (Kraken.Labels.label! "ib_check_block_classes"))
    (h_nsK : (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_seeds")) :
    ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
      W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K →
      I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I →
      ∀ np : Nat, 656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
        TailPL (PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass") :=
  cb_psM_w (code := code) (ro := ro)
    (keepsExtTop_theTier := fun L => ConLecheX86.F2.Compose.PartExtTop.TheTier.keepsExtTop_theTier L)
    (ib_check_block_pass_meets_TailPL := ib_check_block_pass_meets_TailPL) (t_cbp := t_cbp) (t_ci := t_ci) (t_ct := t_ct) (t_nx := t_nx) (t_po := t_po) (t_cs := t_cs) (t_tb := t_tb) (t_al := t_al) (f_ib_check_inds := f_ib_check_inds) (f_ib_check_ctors := f_ib_check_ctors) (f_ib_block_nest_ctx := f_ib_block_nest_ctx) (f_ib_check_positivity := f_ib_check_positivity) (f_ib_class_seeds := f_ib_class_seeds) (f_ib_nest_tbl := f_ib_nest_tbl) (f_ib_alloc := f_ib_alloc) (h_cbcX := h_cbcX) (h_nsK := h_nsK)

end ConLecheX86.F2.Compose.Supply.CbPsMW
