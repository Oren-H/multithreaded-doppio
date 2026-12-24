import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.PosMDis
import ConLecheX86.F2.Compose.Closed.NestCrestKM
import ConLecheX86.F2.Compose.Closed.OpenPisC3M
import ConLecheX86.F2.Compose.Supply.NestIlp
import ConLecheX86.F2.Compose.Supply.G2LeafishM
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Closed.PosMPaid

theorem pos_c3M_rel
    (nest_occ_closed_wholeM : ∀ [XHost] {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
      (_P_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: code) (_P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
      (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k) {n : Nat} (_hn : 96 ≤ n),
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (instLPXK_c3M : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : Lim2}
      (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat}, 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (fieldSortsG_c3M : ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (_V : Views)
      {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (c nd : Nat) (_hnd : 80 + c ≤ nd) (_h48 : 48 ≤ c)
      (_hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")),
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (ncs_all : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : LMap) {Lb : Nat} (_hM : M.Is Lb) (V : Views),
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Nest.ncsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_ctors"))
    (h_inst1M : ConLecheX86.F2.Compose.Closed.NestCrestKM.StmtInst1TierM ConLecheX86.Text.Version37.rodata)
    (h_rapp : ConLecheX86.F2.Compose.Closed.NestCrestK.StmtRappCycleCallees) :
    ∀ (M : LMap) {Lb : Nat}, M.Is Lb →
      ∀ (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
        ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
        ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := by
  intro M Lb hM V _ _ F T hT k hk nd hnd
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  have hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "whnf") :=
    ConLecheX86.F2.Compose.KnotM.whnfMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer") :=
    ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "defeq") :=
    ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hW : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "whnf") :=
    ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F
  have hocc : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 96).Meets 0
      (Kraken.Labels.label! "ib_nest_occ") := by
    obtain ⟨_, hko⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_nest_occ
    exact nest_occ_closed_wholeM (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
      M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hko (Nat.le_refl 96)
  have hilp : (ConLecheX86.F2.Prove.F11.NestN.instLPK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
    ConLecheX86.F2.Compose.Supply.NestIlp.instLPK_of_instLPXK_acc
      (instLPXK_c3M (ro := ConLecheX86.Text.Version37.rodata) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
        (ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL) (Nat.le_refl 32))
  have hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 72).Meets 0
      (Kraken.Labels.label! "ib_nest_canon_crest") :=
    ConLecheX86.F2.Compose.Closed.NestCrestKM.ib_nest_canon_crest_keep_c3M (ro := ConLecheX86.Text.Version37.rodata)
      h_inst1M h_rapp hM V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 72 (Nat.le_refl 72)
  have hncs := ncs_all M hM V hwh hin hdq
  have hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_open_pis") :=
    ConLecheX86.F2.Compose.Closed.GenRecM.openPisEC_c3M (ro := ConLecheX86.Text.Version37.rodata) M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (by decide)
  have hes : (ConLecheX86.F2.Prove.F11.ensureSortKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
      (Kraken.Labels.label! "ensure_sort") :=
    ConLecheX86.F2.Compose.Supply.G2M.ensureSortKC_atM (ro := ConLecheX86.Text.Version37.rodata) M V hW 48 (by decide)
  have hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_field_sorts") :=
    fieldSortsG_c3M (ro := ConLecheX86.Text.Version37.rodata) M V V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl 48 128 (by decide) (by decide) hin hes
  exact ConLecheX86.F2.Compose.Closed.PosMDis.pos_c3M M hM V hocc hilp hcc hncs hop hfs F T hT hk nd hnd

end ConLecheX86.F2.Compose.Closed.PosMPaid
