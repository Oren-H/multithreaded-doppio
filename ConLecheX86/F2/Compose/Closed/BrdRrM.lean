import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Prove.F11.Iota.HNamesWhole
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsLanded
import ConLecheX86.F2.Prove.F11.Iota.LvlEq
import ConLecheX86.F2.Prove.F11.Iota.PartsRelTop
import ConLecheX86.F2.Prove.F11.Iota.ListLvlEq
import ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR
import ConLecheX86.F2.Prove.F11.Iota.ListAnnEq
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Iota.ListAnnEqRText
import ConLecheX86.F2.Prove.F11.Iota.ListLvlEqText
import ConLecheX86.F2.Prove.F11.Iota.LvlEqText
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.BrdRrM

private theorem p3 {a b : Program} (ht : b = a) (h : b <:+: ConLecheX86.Text.Version26.code) :
    a <:+: ConLecheX86.Text.Version26.code := ht ▸ h

variable [XHost]

abbrev HAe : Prop :=
  ∀ (W : ConLecheX86.F2.Prove.F7.KView) [I : IndCtx RState], ConLecheX86.F2.Prove.F11.Iota.ILaw I →
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_ann_eq k → ∀ nd n : Nat,
    @ConLecheX86.F2.Prove.F11.Iota.HNames W I →
    (@ConLecheX86.F2.Prove.F11.Iota.lvlEqC _ W I n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq") →
    (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ W I nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident") →
    (@ConLecheX86.F2.Prove.F11.Iota.annEqC _ W I nd n).Meets 0 (Kraken.Labels.label! "ib_ann_eq")

/-- **`HNames` at the map's tier**: its H area is the whole view's `hOKW`. -/
theorem hnames_tierM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    @ConLecheX86.F2.Prove.F11.Iota.HNames (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I := by
  have hss : ∀ s : RState, (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I.setStore s
      ((ConLecheX86.F2.Compose.TierM.tierOfMR M V).I.store s) = s := fun s => by
    rw [(ConLecheX86.F2.Compose.TierM.tierOfMR M V).setStore_eq, (ConLecheX86.F2.Compose.TierM.tierOfMR M V).store_eq]
  refine @ConLecheX86.F2.Prove.F11.Iota.hnames_of_hokw _ (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hss ?_
  intro fe st hs hok
  exact hok

/-- **`ib_iota_parts_rel` at the map's tier.** -/
theorem ib_iota_parts_rel_c3M (hAe : HAe)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (flk : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k →
      ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv"))
    (flkl : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      ∀ m : Nat, (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (Mr : Nat)
    (hai : (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (32 + Mr) ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "ib_ann_ident")) :
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsRelC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (112 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_rel") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_iota_parts_rel_c3
      ConLecheX86.F2.Compose.Placed3.inf3_ib_iota_parts_rel)
  obtain ⟨_, h_lv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_lvl_eq_c3 ConLecheX86.F2.Compose.Placed3.inf3_ib_lvl_eq)
  obtain ⟨_, h_ae⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_ann_eq_c3 ConLecheX86.F2.Compose.Placed3.inf3_ib_ann_eq)
  obtain ⟨_, h_eq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_equiv_c3 ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv)
  obtain ⟨_, h_eqL⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_equiv_list_c3 ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv_list)
  obtain ⟨_, h_lps⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.Lps_lps_eq_c3 ConLecheX86.F2.Compose.Placed3.inf3_lps_eq)
  obtain ⟨_, h_sps⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_strip_pis_c3 ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis)
  have hIL : ConLecheX86.F2.Prove.F11.Iota.ILaw (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I :=
    ⟨(ConLecheX86.F2.Compose.TierM.tierOfMR M V).store_eq, (ConLecheX86.F2.Compose.TierM.tierOfMR M V).isEquivL_eq⟩
  have hlv : (@ConLecheX86.F2.Prove.F11.Iota.lvlEqC _ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "ib_lvl_eq") :=
    ConLecheX86.F2.Prove.F11.Iota.LvlEq.ib_lvl_eq_meets (V := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (I := (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) hIL h_lv ConLecheX86.Prove.F7.fuelTop (ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC (flk h_eq ConLecheX86.Prove.F7.fuelTop))
      (flkl h_eqL ConLecheX86.Prove.F7.fuelTop)
  have hae := @hAe (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hIL
    _ h_ae (32 + Mr) ConLecheX86.Prove.F7.fuelTop (hnames_tierM M V) hlv hai
  have hsps : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I).Meets 0 (Kraken.Labels.label! "ib_strip_pis") := by
    letI : IndCtx RState := (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    exact ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_meets RState h_sps
  have h := ConLecheX86.F2.Prove.F11.Iota.PartsRel.ib_iota_parts_rel_meetsA (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    hk L (32 + Mr) (ConLecheX86.F2.Prove.F9.LpsEq.lps_eq_meets_f2 h_lps)
    (ConLecheX86.F2.Prove.F11.Iota.ListLvlEq.ib_list_lvl_eq_meetsA (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk hlv)
    hsps
    (ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR.ib_list_ann_eq_meetsR (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (32 + Mr) hk hae)
    (ConLecheX86.F2.Prove.F11.Iota.ListAnnEq.ib_list_ann_eq_meetsA (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (32 + Mr) hk hae)
  rw [show 80 + (32 + Mr) = 112 + Mr from by omega] at h
  exact h

/-- **`ib_rule_reads` at the map's tier**, at room `272 + Mr`, with `ib_iota_parts_rel_c3M`. -/
theorem ib_rule_reads_c3M (hAe : HAe)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (flk : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k →
      ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv"))
    (flkl : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      ∀ m : Nat, (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (Mr : Nat)
    (hai : (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (32 + Mr) ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "ib_ann_ident"))
    (hpo : (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (112 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_of"))
    (hpa : (ConLecheX86.F2.Prove.F11.Iota.iotaPartsAtL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L
      (112 + Mr)).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at")) :
    (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (272 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_rule_reads") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_rule_reads_c3
      ConLecheX86.F2.Compose.Placed3.inf3_ib_rule_reads)
  obtain ⟨_, h_ef⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (p3 ConLecheX86.F2.Compose.CutTieC3.G6a1_env_find_c3 ConLecheX86.F2.Compose.Placed3.inf3_env_find)
  have h := ConLecheX86.F2.Prove.F11.Iota.RuleReads.ib_rule_reads_meets_landed
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L hk (112 + Mr) hpo (ConLecheX86.F2.Compose.Closed.env_find_closed h_ef) hpa
    (ib_iota_parts_rel_c3M hAe M V (ro := ro) flk flkl L Mr hai)
  rw [show 160 + (112 + Mr) = 272 + Mr from by omega] at h
  exact h

end ConLecheX86.F2.Compose.Closed.BrdRrM
