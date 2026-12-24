import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Supply.GivenIMc
import ConLecheX86.F2.Compose.Supply.HtlAt
import ConLecheX86.F2.Compose.Supply.TailFieldM
import ConLecheX86.F2.Compose.Values.TailM
import ConLecheX86.F2.Compose.F11Edges.IsRecKM
import ConLecheX86.F2.Compose.Supply.BoundMClosed
import ConLecheX86.F2.Compose.Supply.IdxMDis
import ConLecheX86.F2.Compose.Supply.PartF
import ConLecheX86.F2.Compose.Bridge.InstListWEM
import ConLecheX86.F2.Compose.Supply.CrecOvlM
import ConLecheX86.F2.Compose.Closed.Part277
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeKeep
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Compose.Supply.PartCrec
import ConLecheX86.F2.Compose.Supply.PopM
import ConLecheX86.F2.Compose.Closed.CheckTablesM
import ConLecheX86.F2.Compose.Closed.RecsKnotM
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.F2.Compose.Closed.RecsPlugM
import ConLecheX86.F2.Compose.Closed.StreamPreM
import ConLecheX86.F2.Compose.Closed.NestedM
import ConLecheX86.F2.Prove.F11.StreamNestedOk32110
import ConLecheX86.F2.Prove.F11.G4.AuxFire32Top151
import ConLecheX86.F2.Compose.Closed.RulesC3
import ConLecheX86.F2.Compose.Supply.StepStream
import ConLecheX86.F2.Compose.Supply.OpenPisM
import ConLecheX86.F2.Prove.F11.G0.OpenPis
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Compose.Bridge.B16MakersM
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapMText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)

namespace ConLecheX86.F2.Compose.Supply.HtlAtKTail

theorem tailField_K :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      (∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors")) →
      (∀ nI : Nat, 128 ≤ nI →
        (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nI).Meets 0
          (Kraken.Labels.label! "ib_field_sorts")) →
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      (∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check")) →
      ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
        (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k → ∀ (BK : BlockRel) (FA : FlagsView)
        (Vs : RecK.ShapeV) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
        (nd nB nI nC nG nR nS nO nT : Nat),
        (∀ R b a p, ConLecheX86.Prove.F11.Drv.ShapeRd R b a p → FA R a p) →
        (∀ R b a p, ConLecheX86.Prove.F11.Drv.ShapeRd R b a p → Vs.ok p a ∧ (ROAcc R → StreamKCheck.VIn Vs R p a ∧ Vs.acc p a)) →
        (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
        (∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧
          tas.length = tms.length ∧ (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧
          OutAll.OutRep OV gs ows tas tms) →
        (∀ (σ : RState) fe x R R32 m M rP,
          ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN).V fe x σ →
          Dgen.TmLiveG σ.store M →
          (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR σ.store R m M rP) →
        (ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB ∧ 128 ≤ nI ∧ 192 ≤ nS ∧
          ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG ∧ 96 ≤ nT) →
        (32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
          64 + Vs.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd) →
        ∀ (FAp : FlagsView),
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0
          (Kraken.Labels.label! "ib_check_block_tail") := by
  intro ro _ _ M V f_ib_check_ctors hfs F h_gen
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  have pay_dw : ConLecheX86.F2.Compose.Supply.IdxMDis.InstListDwF := by
    intro X f1 f2 f3 f4 f5 f6 f7 f8
    exact @ConLecheX86.F2.Compose.Supply.Part117.instList_dw_f X f1 f2 f3 f4 f5 f6 f7 f8
  have pay_ilwe : ConLecheX86.F2.Compose.Supply.IdxMDis.InstListWCOfRangeCEM := by
    intro X
    exact @ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM X
  refine ConLecheX86.F2.Compose.Supply.TailFieldM.tailField_atM (ro := ro) M V
    (fun T => ConLecheX86.F2.Prove.F11.G2.isRecKC T)
    (fun T nd => ConLecheX86.F2.Prove.F11.Drv.crbIC T nd)
    (ConLecheX86.F2.Compose.Values.TailM.ib_check_block_tail_atM (ro := ro) M V)
    (fun hk hma hlh hww nd h1 h2 =>
      ConLecheX86.F2.Compose.F11Edges.IsRecKM.ib_is_rec_closedKM_tierOfM M V hk hma hlh hww nd h1 h2)
    (ConLecheX86.F2.Compose.Supply.BoundMClosed.h_bound_atM (ro := ro) M V)
    (ConLecheX86.F2.Compose.Supply.IdxMDis.idxEC_tierOfM (ro := ro) pay_dw pay_ilwe M V)
    (ConLecheX86.F2.Compose.Supply.CrecOvlM.h_cons_atM (ro := ro) M V)
    (ConLecheX86.F2.Compose.Supply.CrecOvlM.h_crb_atM (ro := ro) M V)
    (ConLecheX86.F2.Compose.Supply.PopM.h_pop_atM (ro := ro) M V)
    (ConLecheX86.F2.Compose.Closed.CheckTablesM.h_tab_atM (ro := ro) M V)
    (fun F' => ConLecheX86.F2.Compose.Closed.RecsKnotM.h_recs_c3M (ro := ro) M V F' ?knot ?leaf)
    f_ib_check_ctors hfs F h_gen
  case leaf =>
    intro M' L2 L T hV k hk nd hnd kap kla kpi kbv kle kpr kwr hap hla hpi hbv hle hpr hwr
    exact ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_checker2M M' L T hV hk nd hnd
      hap hla hpi hbv hle hpr hwr
  case knot =>
    intro ro' _ M' V' har hW hI hD nd hnd
    obtain ⟨_, p_gf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro')
      ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
    exact ConLecheX86.F2.Compose.Closed.RecsPlugM.ib_stream_recs_check32_knotM (ro := ro') M' V'
      (by
        intro M'' V'' nd' hnd' LK K' KL hLP hCR hUR
        exact ConLecheX86.F2.Compose.Closed.StreamPreM.ib_stream_pre_tierOfM (ro := ro') M'' V'' nd' hnd'
          KL hLP hCR hUR)
      (fun M'' V'' har' nd' hnd' =>
        ConLecheX86.F2.Compose.Closed.NestedM.ib_stream_nested_ok32_atM (ro := ro') M'' V''
          (fun T _ _ hk nd nf ns nl nm nb hF hS hL hLL hB hnm hnb hnd =>
            ConLecheX86.F2.Prove.F11.StreamNested32.ib_stream_nested_ok_meets_fireFR32 T hk nd nf ns nl nm nb
              hF hS hL hLL hB hnm hnb hnd)
          (fun hk T nd dR hnd ha hr =>
            ConLecheX86.F2.Prove.F11.G4.AuxFire32Top151.ib_aux_rule_fire32_meets hk T nd dR hnd ha hr)
          har' nd' hnd')
      (by
        intro T na nd' hA hnd'
        exact ConLecheX86.F2.Compose.Closed.RulesC3.ib_stream_rules_check_closed_c3_binds (ro := ro')
          T na nd' hA hnd')
      (fun T hP hI' hD' _ hk nd' hnd' =>
        ConLecheX86.F2.Compose.Supply.StepStream.supply_ib_rule_agree T hP hI' hD' hk nd' hnd')
      (by
        intro M'' L2 L T hV nd' hnd' k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww
          h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww
        haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro'
        haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro'
        exact ConLecheX86.F2.Compose.Supply.OpenPisM.openPisIC_whole_fM
          (by
            intro Y σ _ _ W k hk hil hfv
            exact @ConLecheX86.F2.Prove.F11.G0.OpenPis.ib_open_pis_meets Y σ _ _ W k hk hil hfv)
          pay_dw pay_ilwe
          (fun hk => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hk)
          (fun hk => ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hk)
          (fun hk => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk)
          (fun hk => ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk)
          (fun hk => ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hk)
          (fun hk => ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk)
          (fun hk => ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hk)
          (fun hk hr cal hgo g dd => ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text hk hr cal hgo g dd)
          (fun hk => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hk p_gf)
          M'' L T hV hnd' h_op h_mf h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww)
      har hW hI hD nd hnd

example := ConLecheX86.F2.Compose.Supply.HtlAt.htl_at (tailField_atM := @tailField_K)

end ConLecheX86.F2.Compose.Supply.HtlAtKTail
