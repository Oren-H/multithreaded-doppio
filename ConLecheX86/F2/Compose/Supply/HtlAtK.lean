import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.HtlAt
import ConLecheX86.F2.Compose.Supply.HpsAtP
import ConLecheX86.F2.Compose.Supply.CbProdM
import ConLecheX86.F2.Compose.Closed.FieldSortsC3M
import ConLecheX86.F2.Compose.Closed.FieldSortsC3
import ConLecheX86.F2.Compose.Closed.F4Levels
import ConLecheX86.F2.Compose.Closed.lvl_leq
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)

namespace ConLecheX86.F2.Compose.Supply.HtlAtK

theorem knotFns_K
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n).WL := by
  intro _ _ P n
  exact hc3 P.M P.is (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n)

theorem fieldSorts_K :
    ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
      (T : ConLecheX86.F2.Prove.F11.TierI) (_hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
      (c nd : Nat) (_hnd : 80 + c ≤ nd) (_h48 : 48 ≤ c)
      (_hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")),
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") := by
  intro _ ro _ M V T hTV c nd hnd h48 hin hes
  exact ConLecheX86.F2.Compose.Closed.FieldSortsC3M.fieldSortsG_c3M_at_views (ro := ro)
    M V T hTV c nd hnd h48 hin hes

theorem ctors_at_K
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ctors_closedM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat)
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC
          (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n))
          nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors") :=
  ConLecheX86.F2.Compose.Supply.HpsAtP.ctors_at (@knotFns_K hc3) @ctors_closedM

/-- **`∀ P n, HTlAt P n` from `hc3`**, relative to `ctors_closedM`, `tailField_atM`
and `gen_rec_check_atM`, each typed as its consumer takes it. -/
theorem htl_atK
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ctors_closedM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors"))
    (tailField_atM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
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
          ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG ∧ 32 ≤ nT) →
        (32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
          64 + Vs.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd) →
        ∀ (FAp : FlagsView),
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0
          (Kraken.Labels.label! "ib_check_block_tail"))
    (gen_rec_check_atM : ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check")) :
    ∀ (P : MapAt) (n : Nat), ConLecheX86.F2.Compose.Supply.GivenIMc.HTlAt P n :=
  ConLecheX86.F2.Compose.Supply.HtlAt.htl_at (@ctors_at_K hc3 @ctors_closedM) @tailField_atM
    @ConLecheX86.F2.Compose.Supply.CbProdM.cb_tlM @gen_rec_check_atM @fieldSorts_K (@knotFns_K hc3)

end ConLecheX86.F2.Compose.Supply.HtlAtK
