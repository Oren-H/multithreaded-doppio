import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Supply.HtlAtK
import ConLecheX86.F2.Compose.Supply.HtlAtKTail
import ConLecheX86.F2.Compose.Closed.CtorsClosedMKnot
import ConLecheX86.F2.Compose.Supply.IdxMDis
import ConLecheX86.F2.Compose.Supply.PartF
import ConLecheX86.F2.Compose.Bridge.InstListWEM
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

namespace ConLecheX86.F2.Compose.Supply.HtlAtKC

theorem openPisC_wkE_fM_K : ConLecheX86.F2.Compose.Supply.IdxM.OpenPisCWkEFM :=
  ConLecheX86.F2.Compose.Supply.IdxMDis.openPisC_wkE_fM_dis
    (by
      intro X f1 f2 f3 f4 f5 f6 f7 f8
      exact @ConLecheX86.F2.Compose.Supply.Part117.instList_dw_f X f1 f2 f3 f4 f5 f6 f7 f8)
    (by
      intro X
      exact @ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM X)

/-- **`∀ P n, HTlAt P n` from `hc3`**, relative only to `gen_rec_check_atM`. -/
theorem htl_atKC
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (gen_rec_check_atM : ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version30.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check")) :
    ∀ (P : MapAt) (n : Nat), ConLecheX86.F2.Compose.Supply.GivenIMc.HTlAt P n :=
  ConLecheX86.F2.Compose.Supply.HtlAtK.htl_atK hc3
    (@ConLecheX86.F2.Compose.Closed.CtorsClosedMKnot.ctors_closedM openPisC_wkE_fM_K)
    @ConLecheX86.F2.Compose.Supply.HtlAtKTail.tailField_K @gen_rec_check_atM

end ConLecheX86.F2.Compose.Supply.HtlAtKC
