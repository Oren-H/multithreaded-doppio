import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.Prove.F11.G2.IdxSortsE
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR1
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.Supply.TailSupply
import ConLecheX86.Prove.F11.Drv.TailFA
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.RecK
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.G2.IsRecK
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.Carried12
import ConLecheX86.F2.Compose.Closed.Part293g
import ConLecheX86.F2.Compose.Closed.StreamC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.F11.Drv.TailMeets32
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheckText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Values.TailM

abbrev DrvG32F2 : Prop :=
  ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k →
    ∀ (BK : BlockRel) (FA : FlagsView) (V : RecK.ShapeV)
      (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
      (nd nB nI nC nG nR nS nO nT : Nat),
    (∀ R b a p, ShapeRd R b a p → FA R a p) →
    (∀ R b a p, ShapeRd R b a p → V.ok p a ∧ (ROAcc R → StreamKCheck.VIn V R p a ∧ V.acc p a)) →
    (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
    (∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧ tas.length = tms.length ∧
      (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧ OutAll.OutRep OV gs ows tas tms) →
    (∀ (σ : RState) fe x R R32 m M rP,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN).V fe x σ →
      Dgen.TmLiveG σ.store M →
      (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR32 σ.store R R32 m M rP) →
    (32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
      64 + V.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd) →
    (ConLecheX86.F2.Prove.F11.G2.isRecKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)).Meets 0
      (Kraken.Labels.label! "ib_is_rec") →
    (@ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC RState I).Meets 0
      (Kraken.Labels.label! "ib_block_flags_check") →
    (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) FA nB).Meets 0 (Kraken.Labels.label! "ib_check_bound") →
    (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) nI).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts") →
    (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) nC).Meets 0 (Kraken.Labels.label! "ib_cons_ctors") →
    RecK.nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit") →
    (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) nG).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") →
    (StreamKCheck.kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check") →
    (ConLecheX86.F2.Prove.F11.Drv.crbIC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) nR).Meets 0
      (Kraken.Labels.label! "ib_cons_recs_bare") →
    (OutAll.roC OV).Meets 0 (Kraken.Labels.label! "ib_rule_out_all") →
    (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FR32 nS).Meets 0
      (Kraken.Labels.label! "ib_stream_recs_check") →
    (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) nO).Meets 0
      (Kraken.Labels.label! "ovl_pop_to") →
    (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) nT).Meets 0
      (Kraken.Labels.label! "ib_check_tables") →
    ∀ (FAp : FlagsView),
    (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0
      (Kraken.Labels.label! "ib_check_block_tail")

/-- **The tail field `ib_check_block_tail` at the map `M`, relative to the driver**, from `h_drv`, with the callee
contracts that read the view taken at the map's tier. -/
theorem ib_check_block_tail_atM_rel [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (h_drv : DrvG32F2)
    (bf_meets : ConLecheX86.F2.Compose.Closed.Part293g.BfMeetsF2)
    (h_isRec : (ConLecheX86.F2.Prove.F11.G2.isRecKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_is_rec"))
    (h_bound : ∀ nB : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB →
      (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound"))
    (h_idx : ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI).Meets 0
        (Kraken.Labels.label! "ib_check_idx_sorts"))
    (h_cons : ∀ nC : Nat,
      (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nC).Meets 0
        (Kraken.Labels.label! "ib_cons_ctors"))
    (h_gen : ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
      (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
        (Kraken.Labels.label! "ib_gen_rec_check"))
    (h_crb : ∀ nR : Nat, (ConLecheX86.F2.Prove.F11.Drv.crbIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nR).Meets 0
      (Kraken.Labels.label! "ib_cons_recs_bare"))
    (h_pop : ∀ nO : Nat, (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nO).Meets 0
      (Kraken.Labels.label! "ovl_pop_to"))
    (h_tab : ∀ nT : Nat, 96 ≤ nT →
      (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nT).Meets 0
        (Kraken.Labels.label! "ib_check_tables"))
    (h_recs : ∃ FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop,
      (∀ (σ : RState) fe x R R32 m M' rP,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x σ →
        Dgen.TmLiveG σ.store M' →
        (∃ tm, InRO R m tm ∧ TmOK M' tm ∧ Dgen.U32In R32 (tmDs tm) M'.ds) → FR32 σ.store R R32 m M' rP) ∧
      ∀ nS : Nat, 288 ≤ nS →
        (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) FR32 nS).Meets 0
          (Kraken.Labels.label! "ib_stream_recs_check")) :
    ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k → ∀ (BK : BlockRel) (FA : FlagsView)
      (Vs : RecK.ShapeV) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
      (nd nB nI nC nG nR nS nO nT : Nat),
      (∀ R b a p, ShapeRd R b a p → FA R a p) →
      (∀ R b a p, ShapeRd R b a p → Vs.ok p a ∧ (ROAcc R → StreamKCheck.VIn Vs R p a ∧ Vs.acc p a)) →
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
  intro W K I hI hN hW hK hIt k hk BK _FA _Vs _FR OV nd nB nI nC nG nR _nS nO nT _hFA _hV hBK hOV _hFR' hfl
    hnd FAp
  subst hW; subst hK; subst hIt
  obtain ⟨FR32, hFR, hrecs⟩ := h_recs
  have hcc : 128 ≤ ConLecheX86.F2.Prove.F9.Arms.ccvNeed := by decide
  obtain ⟨_, h_bf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_block_flags_check
  obtain ⟨_, h_rk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_rec_k_expected
  obtain ⟨_, h_ro⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_rule_out_all
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  letI : ConLecheX86.Model.Ind.IndCtx RState := (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
  exact h_drv
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I hI hN hk
    BK ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView ConLecheX86.Prove.F11.shapeV FR32 OV
    nd nB nI nC nG nR 288 nO nT
    (fun _ _ _ _ h => ConLecheX86.Prove.F11.Drv.TailFA.faView_of_shapeRd h)
    ConLecheX86.Compose.Supply.TailSupply.hV_shapeV hBK hOV hFR
    (by
      refine ⟨hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.1, ?_, hnd.2.2.2.2.2.2.2.1,
        ?_, hnd.2.2.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2.2.2⟩
      · show 64 + 0 ≤ nd; omega
      · have := hnd.2.2.1; have := hfl.1; omega)
    h_isRec
    (ConLecheX86.F2.Compose.Closed.Part293g.ib_block_flags_check_closed bf_meets
      (code := ConLecheX86.Text.Version26.code) (ro := ro)
      ConLecheX86.F2.Compose.Placed3.inf3_ib_member_flags_check ConLecheX86.F2.Compose.Placed3.inf3_env_find_table
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_zeroness h_bf)
    (h_bound nB hfl.1) (h_idx nI hfl.2.1) (h_cons nC)
    (ConLecheX86.F2.Prove.F11.Carried12.ib_block_nested_bit_meets_f2 h_rk) (h_gen nG hfl.2.2.2.1)
    (ConLecheX86.F2.Compose.Closed.StreamC3.ib_stream_k_check_closed_c3_shapeV (ro := ro)) (h_crb nR)
    (ConLecheX86.F2.Prove.F11.Carried12.ib_rule_out_all_meets_f2 OV h_ro
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al))
    (hrecs 288 (Nat.le_refl _)) (h_pop nO) (h_tab nT hfl.2.2.2.2) FAp

theorem drvG32F2 : DrvG32F2 := by
  intro _ W K I hI hN k hk BK FA V FR32 OV nd nB nI nC nG nR nS nO nT hFA hV hBK hOV hFR hnd h_isRec h_flags
    h_bound h_idx h_cons h_nested h_gen h_kc h_crb h_out h_recs h_pop h_tab FAp
  exact ConLecheX86.F2.Prove.F11.Drv.ib_check_block_tail_meets_G32 W K I hI hN hk BK FA V FR32 OV
    nd nB nI nC nG nR nS nO nT hFA hV hBK hOV hFR hnd h_isRec h_flags h_bound h_idx h_cons h_nested h_gen h_kc
    h_crb h_out h_recs h_pop h_tab FAp

theorem bfMeetsF2 : ConLecheX86.F2.Compose.Closed.Part293g.BfMeetsF2 := by
  intro σ _ _ k hk hz hm he
  exact ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.ib_block_flags_check_meets hk hz hm he

theorem ib_check_block_tail_atM [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (h_isRec : (ConLecheX86.F2.Prove.F11.G2.isRecKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_is_rec"))
    (h_bound : ∀ nB : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB →
      (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound"))
    (h_idx : ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI).Meets 0
        (Kraken.Labels.label! "ib_check_idx_sorts"))
    (h_cons : ∀ nC : Nat,
      (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nC).Meets 0
        (Kraken.Labels.label! "ib_cons_ctors"))
    (h_gen : ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
      (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
        (Kraken.Labels.label! "ib_gen_rec_check"))
    (h_crb : ∀ nR : Nat, (ConLecheX86.F2.Prove.F11.Drv.crbIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nR).Meets 0
      (Kraken.Labels.label! "ib_cons_recs_bare"))
    (h_pop : ∀ nO : Nat, (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nO).Meets 0
      (Kraken.Labels.label! "ovl_pop_to"))
    (h_tab : ∀ nT : Nat, 96 ≤ nT →
      (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nT).Meets 0
        (Kraken.Labels.label! "ib_check_tables"))
    (h_recs : ∃ FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop,
      (∀ (σ : RState) fe x R R32 m M' rP,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x σ →
        Dgen.TmLiveG σ.store M' →
        (∃ tm, InRO R m tm ∧ TmOK M' tm ∧ Dgen.U32In R32 (tmDs tm) M'.ds) → FR32 σ.store R R32 m M' rP) ∧
      ∀ nS : Nat, 288 ≤ nS →
        (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) FR32 nS).Meets 0
          (Kraken.Labels.label! "ib_stream_recs_check")) :
    ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k → ∀ (BK : BlockRel) (FA : FlagsView)
      (Vs : RecK.ShapeV) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
      (nd nB nI nC nG nR nS nO nT : Nat),
      (∀ R b a p, ShapeRd R b a p → FA R a p) →
      (∀ R b a p, ShapeRd R b a p → Vs.ok p a ∧ (ROAcc R → StreamKCheck.VIn Vs R p a ∧ Vs.acc p a)) →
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
      (Kraken.Labels.label! "ib_check_block_tail") :=
  ib_check_block_tail_atM_rel (ro := ro) M V drvG32F2 bfMeetsF2 h_isRec h_bound h_idx h_cons h_gen h_crb h_pop h_tab h_recs

end ConLecheX86.F2.Compose.Values.TailM
