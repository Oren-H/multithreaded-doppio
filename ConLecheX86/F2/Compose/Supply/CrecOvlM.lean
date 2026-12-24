import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Compose.Bridge.OvlKeep
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.F2.Prove.Env.OvlPush
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Compose.Supply.PartCrec
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeKeep
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Compose.Closed.Part277
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareText
import ConLecheX86.F2.Prove.Env.OvlPushText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Supply.CrecOvlM

variable [XHost]

/-- **`ib_crec_make` in `crecMakeIC` at the map tier** `TierM.tierOfM M V`, record relation `CR0`. -/
theorem crecMakeIC_atM
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k) :
    (ConLecheX86.F2.Prove.F11.G2.crecMakeIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      ConLecheX86.Prove.F11.Blk.CR0 nd).Meets 0 (Kraken.Labels.label! "ib_crec_make") :=
  ConLecheX86.F2.Compose.Supply.PartCrec.crecMake_meets_any (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h) nd hk

theorem ovlPushICN_atM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views) (nd : Nat) {k ke : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.ovl_push k) (he : XInfixAt ConLecheX86.Text.Version29.fn.x2_ends ke) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPushICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      ConLecheX86.Prove.F11.Blk.CR0 nd).Meets 0 (Kraken.Labels.label! "ovl_push") :=
  ConLecheX86.F2.Compose.Bridge.ovlPushIC_of_ovlPushC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    (ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M V.WL) ConLecheX86.Prove.F11.Blk.CR0
    (fun _ _ _ h => h) nd (ConLecheX86.F2.Prove.Env.OvlPush.ovl_push_meets hk he)

/-- **`ib_crec_make` in the keeping form `crecMakeECK` at the map tier**, through the link
`envLinkE (WholeM.wholeKView M V.WL)`, record relation `CR0`. -/
theorem crecMakeECK_atM
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k) :
    (ConLecheX86.F2.Prove.F11.G2.crecMakeECK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
      ConLecheX86.Prove.F11.Blk.CR0 nd).Meets 0 (Kraken.Labels.label! "ib_crec_make") :=
  ConLecheX86.F2.Prove.F11.Blk.ib_crec_make_meetsK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) (fun _ => rfl)
    ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h) nd hk

theorem ovlPushECK_atM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views) (nd : Nat) {k ke : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.ovl_push k) (he : XInfixAt ConLecheX86.Text.Version29.fn.x2_ends ke) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPushECK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
      ConLecheX86.Prove.F11.Blk.CR0 nd).Meets 0 (Kraken.Labels.label! "ovl_push") :=
  ConLecheX86.F2.Compose.Bridge.ovlPushICK_keepL_of_ovlPushC V.L2
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    (ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M V.WL) ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h)
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) (fun _ => rfl) nd
    (ConLecheX86.F2.Prove.Env.OvlPush.ovl_push_meets hk he)

theorem crb_atM
    {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views)
    (nd na nm np : Nat) (hle : na ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Drv.crbIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_cons_recs_bare") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_cons_recs_bare
  obtain ⟨k_al, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨k_cm, h_cm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_crec_make
  obtain ⟨k_op, h_op⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ovl_push
  obtain ⟨_, h_xe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  exact ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ib_cons_recs_bare_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd na nm np hle
    ConLecheX86.Prove.F11.Blk.CR0
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) na
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al))
    (crecMakeIC_atM M V nm h_cm) (ovlPushICN_atM M V np h_op h_xe)

theorem h_crb_atM
    {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views) :
    ∀ nR : Nat, (ConLecheX86.F2.Prove.F11.Drv.crbIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nR).Meets 0
      (Kraken.Labels.label! "ib_cons_recs_bare") :=
  fun nR => crb_atM (ro := ro) M V nR nR nR nR
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem cons_atM
    {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views)
    (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "ib_cons_ctors") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_cons_ctors
  obtain ⟨k_al, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨k_cm, h_cm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_crec_make
  obtain ⟨k_op, h_op⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ovl_push
  obtain ⟨_, h_xe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  exact ConLecheX86.F2.Compose.Closed.Part277.ib_cons_ctors_closed_of (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd hk h_al
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    ConLecheX86.Prove.F11.Blk.CR0
    (crecMakeECK_atM M V nd h_cm) (ovlPushECK_atM M V nd h_op h_xe)

theorem h_cons_atM
    {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : Views) :
    ∀ nC : Nat, (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nC).Meets 0
      (Kraken.Labels.label! "ib_cons_ctors") :=
  fun nC => cons_atM (ro := ro) M V nC

end ConLecheX86.F2.Compose.Supply.CrecOvlM

/-! Axiom prints (guarded). -/
