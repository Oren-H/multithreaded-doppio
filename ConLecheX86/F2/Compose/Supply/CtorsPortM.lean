import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Prove.F11.G2.SumCtor
import ConLecheX86.F2.Prove.F11.G2.SumCtorEC
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.Leaf.CtorResid
import ConLecheX86.F2.Prove.F11.Leaf.StructDoms
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsText
import ConLecheX86.F2.Prove.F11.Leaf.StructDomsText
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidText
import ConLecheX86.F2.Prove.F11.G2.CtorsText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.CtorsPortM

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (cStackSlack)

theorem sum_ctor_closed_of_two [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_st_mk_lzero : ConLecheX86.Text.Version26.fn.st_mk_lzero <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code)
    (P_ib_struct_ctor_resid : ConLecheX86.Text.F2.fn.ib_struct_ctor_resid <:+: code)
    (P_ib_check_struct_doms : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: code)
    (P_ib_param_levels : ConLecheX86.Text.F2.fn.ib_param_levels <:+: code)
    (P_ib_field_sorts : ConLecheX86.Text.F2.fn.ib_field_sorts <:+: code)
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code)
    (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_sum_ctor k)
    (c nd : Nat) (hnd : 80 + c ≤ nd)
    (cR : Nat) (hcR : 64 + cR ≤ nd) (hcR24 : 24 ≤ cR)
    (c_pl : Nat) (hc_pl : c_pl + 64 ≤ cStackSlack)
    (hcv : (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC T nd).Meets 0
      (Kraken.Labels.label! "check_constant_val"))
    (hsp : (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC T nd).Meets 0
      (Kraken.Labels.label! "ib_strip_pis_body"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T c_pl).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (ConLecheX86.F2.Prove.F11.Leaf.mkLListK T c_pl).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hmcR : (ConLecheX86.F2.Prove.F11.mkConstK T cR).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hmbR : (ConLecheX86.F2.Prove.F11.mkBVarK T cR).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hslR : (ConLecheX86.F2.Prove.F11.spineLenK T cR).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0
      (Kraken.Labels.label! "ib_field_sorts"))
    (hmc : (ConLecheX86.F2.Prove.F11.mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hcr : (ConLecheX86.F2.Prove.F11.constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (ConLecheX86.F2.Prove.F11.G2.sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor") := by
  obtain ⟨k_res, h_res⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_struct_ctor_resid
  obtain ⟨k_sd, h_sd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_check_struct_doms
  obtain ⟨k_pl, h_pl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_param_levels
  obtain ⟨k_al, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨k_sp, h_sp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_spine
  exact ConLecheX86.F2.Prove.F11.G2.SumCtor.ib_check_sum_ctor_meets T hk nd hcv hsp
    (ConLecheX86.F2.Prove.F11.Leaf.CtorResid.ib_struct_ctor_resid_meets T h_res cR nd hcR
      (ConLecheX86.F2.Prove.F11.Leaf.ParamLevels.ib_param_levels_meets T h_pl c_pl cR hcR24 hc_pl hlp hll)
      hmcR hmbR hslR)
    hop
    (ConLecheX86.F2.Prove.F11.Leaf.StructDoms.ib_check_struct_doms_meets T h_sd nd (by omega) hdq)
    (ConLecheX86.F2.Prove.F11.Leaf.ParamLevels.ib_param_levels_meets T h_pl c_pl nd (by omega) hc_pl hlp hll)
    hmc hsl
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T nd
      (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al))
    (ConLecheX86.F2.Compose.Bridge.B24.spine_fill_meetsG h_sp) hcr hfs

theorem ctors_closed_of_two [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_ib_check_sum_ctor : ConLecheX86.Text.F2.fn.ib_check_sum_ctor <:+: code)
    (P_st_mk_lzero : ConLecheX86.Text.Version26.fn.st_mk_lzero <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code)
    (P_ib_struct_ctor_resid : ConLecheX86.Text.F2.fn.ib_struct_ctor_resid <:+: code)
    (P_ib_check_struct_doms : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: code)
    (P_ib_param_levels : ConLecheX86.Text.F2.fn.ib_param_levels <:+: code)
    (P_ib_field_sorts : ConLecheX86.Text.F2.fn.ib_field_sorts <:+: code)
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code)
    (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k)
    (c nd : Nat) (hnd : 80 + c ≤ nd)
    (cR : Nat) (hcR : 64 + cR ≤ nd) (hcR24 : 24 ≤ cR)
    (c_pl : Nat) (hc_pl : c_pl + 64 ≤ cStackSlack)
    (hcv : (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC T nd).Meets 0
      (Kraken.Labels.label! "check_constant_val"))
    (hsp : (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC T nd).Meets 0
      (Kraken.Labels.label! "ib_strip_pis_body"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T c_pl).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (ConLecheX86.F2.Prove.F11.Leaf.mkLListK T c_pl).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hmcR : (ConLecheX86.F2.Prove.F11.mkConstK T cR).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hmbR : (ConLecheX86.F2.Prove.F11.mkBVarK T cR).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hslR : (ConLecheX86.F2.Prove.F11.spineLenK T cR).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0
      (Kraken.Labels.label! "ib_field_sorts"))
    (hmc : (ConLecheX86.F2.Prove.F11.mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hcr : (ConLecheX86.F2.Prove.F11.constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (ConLecheX86.F2.Prove.F11.G2.ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors") := by
  obtain ⟨k_sc, h_sc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_check_sum_ctor
  exact ConLecheX86.F2.Prove.F11.G2.Ctors.ib_check_ctors_meets T hk nd
    (sum_ctor_closed_of_two (code := code) (ro := ro) P_st_mk_lzero P_st_gen_fix P_ib_struct_ctor_resid
      P_ib_check_struct_doms P_ib_param_levels P_ib_field_sorts P_ib_alloc P_spine
      T h_sc c nd hnd cR hcR hcR24 c_pl hc_pl hcv hsp hdq hlp hll hmcR hmbR hslR hop hfs hmc hsl hcr)

theorem ctors_atM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcv : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "check_constant_val"))
    (hsp : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_strip_pis_body"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
      (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (ConLecheX86.F2.Prove.F11.Leaf.mkLListK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
      (Kraken.Labels.label! "st_mk_llist"))
    (hmcR : (ConLecheX86.F2.Prove.F11.mkConstK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 24).Meets 0
      (Kraken.Labels.label! "st_mk_const"))
    (hmbR : (ConLecheX86.F2.Prove.F11.mkBVarK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 24).Meets 0
      (Kraken.Labels.label! "st_mk_bvar"))
    (hslR : (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 24).Meets 0
      (Kraken.Labels.label! "spine_len"))
    (hop : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_open_pis"))
    (hfs : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_field_sorts"))
    (hmc : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.mkConstK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "st_mk_const"))
    (hsl : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "spine_len"))
    (hcr : ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.constsResolveK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "consts_resolve")) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors") := by
  intro k hk nd hccv
  have hcc : ConLecheX86.F2.Prove.F9.Arms.ccvNeed = 2096 := by
    unfold ConLecheX86.F2.Prove.F9.Arms.ccvNeed ConLecheX86.F2.Prove.F9.Arms.calleeNeed; rfl
  rw [hcc] at hccv
  exact ctors_closed_of_two (code := ConLecheX86.Text.Version26.code) (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_sum_ctor
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_struct_ctor_resid
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_check_struct_doms
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_param_levels
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_field_sorts
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_spine
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk 48 nd (by omega) 24 (by omega) (by omega)
    0 (by unfold cStackSlack; omega)
    (hcv nd (by rw [hcc]; omega)) (hsp nd (by rw [hcc]; omega)) hdq hlp hll hmcR hmbR hslR
    (hop nd (by rw [hcc]; omega)) (hfs nd (by rw [hcc]; omega))
    (hmc nd (by rw [hcc]; omega)) (hsl nd (by rw [hcc]; omega)) (hcr nd (by rw [hcc]; omega))

end ConLecheX86.F2.Compose.Supply.CtorsPortM
