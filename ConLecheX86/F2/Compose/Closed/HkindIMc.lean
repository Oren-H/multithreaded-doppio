import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Placed3C16.Part1
import ConLecheX86.F2.Prove.F9.DeclKindX
import ConLecheX86.F2.Compose.Supply.CalleesMapC16
import ConLecheX86.F2.Compose.Supply.RestIMc
import ConLecheX86.F2.Compose.Supply.RestPlacedC16
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Supply.RestIMcB
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.HkindIMc

abbrev RO : Program := ConLecheX86.Text.Version14.rodata

theorem hkind_of_armsX
    (ha : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs,
      ConLecheX86.Prove.F9.Decl.Kind.ArmsX (ConLecheX86.F2.Compose.ValueM.IM a) 0) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO],
      (ConLecheX86.Prove.F9.ArmX.kindXC (ConLecheX86.F2.Compose.ValueM.IMc a) none).Meets 0
        (Kraken.Labels.label! "decl_kind") := by
  intro a _ _
  obtain ⟨_, hdk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3C16.inf3_decl_kind
  exact ConLecheX86.F2.Prove.F9.Decl.Kind.declKindX_meets_f2 _ hdk (Nat.zero_le _) (ha a)

theorem hkind_of_rest
    (keepsDecl_AW_closed : ∀ [XHost] (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (s : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs,
      ConLecheX86.F2.Compose.Supply.CalleesMapC16.Supplied
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a) a.b.size)
    (h : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs,
      ConLecheX86.F2.Compose.Supply.CalleesMapC16.Rest
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a) a.b.size) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO],
      (ConLecheX86.Prove.F9.ArmX.kindXC (ConLecheX86.F2.Compose.ValueM.IMc a) none).Meets 0
        (Kraken.Labels.label! "decl_kind") := by
  intro a _ _
  exact hkind_of_armsX
    (fun a => ConLecheX86.F2.Compose.Supply.CalleesMapC16.armsX_IM_rest (ro := RO)
      (fun V => keepsDecl_AW_closed V) (fun a => s a) (fun a => h a) a) a

open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

theorem hkind_IMc
    (keepsDecl_AW_closed : ∀ [XHost] (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (s : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs,
      ConLecheX86.F2.Compose.Supply.CalleesMapC16.Supplied (mapAtOf a) a.b.size)
    (infer_bridge : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.Supply.RestIMc.InferAt P n →
      (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer"))
    (defeq_bridge : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.Supply.RestIMc.DefeqAt P n →
      (ConLecheX86.F2.Prove.F9.Arms.defeqCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq"))
    (mkLZero_bridge : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
      (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (lvlEquiv_bridge : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      (∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
        (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
          (Kraken.Labels.label! "lvl_equiv")) →
      (ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (natOp_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (byteOp_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.Arms.byteOpCR (armsAt P n) (armsAt P n).K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (ofList_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.Arms.ofListCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (reducePin_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.Arms.reducePinCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (divMod_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO],
      ∀ {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
      XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0 →
      XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
      XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC →
      ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.PinsC.divModXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (g : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs,
      ConLecheX86.F2.Compose.Supply.RestIMc.Given (mapAtOf a) a.b.size) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO],
      (ConLecheX86.Prove.F9.ArmX.kindXC (ConLecheX86.F2.Compose.ValueM.IMc a) none).Meets 0
        (Kraken.Labels.label! "decl_kind") := by
  intro a _ _
  refine hkind_of_rest keepsDecl_AW_closed s ?_ a
  intro _ _ a'
  exact ConLecheX86.F2.Compose.Supply.RestPlacedC16.rest_IMc_placed0 (ro := RO)
    (fun h_zero hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC =>
      ConLecheX86.F2.Compose.Supply.RestIMc.rest_IMc
        (infer_bridge) (defeq_bridge) h_zero (fun hk0 => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lzero_c3 (ro := RO) hk0) (mkLZero_bridge)
        (ConLecheX86.F2.Compose.Supply.RestIMcB.lvl_equiv_wTg_f2_closed (ro := RO))
        (lvlEquiv_bridge) (natOp_at) (byteOp_at) (ofList_at) (reducePin_at) hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC
        (fun hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 => divMod_at hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10)
        (fun a => g a) a')

end ConLecheX86.F2.Compose.Closed.HkindIMc
