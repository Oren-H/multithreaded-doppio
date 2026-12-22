import ConLecheX86Text.Checker5
import AsmRead
import ConLecheX86Text.F0Exits
import ConLecheX86Text.F11Class1
import ConLecheX86Text.F11Crec1
import ConLecheX86Text.F11Drv1
import ConLecheX86Text.F11G0_1
import ConLecheX86Text.F11G2_1
import ConLecheX86Text.F11G4T1
import ConLecheX86Text.F11G4_1
import ConLecheX86Text.F11Gen1
import ConLecheX86Text.F11Inst1
import ConLecheX86Text.F11IotaRead1
import ConLecheX86Text.F11Nest1
import ConLecheX86Text.F11Nest2
import ConLecheX86Text.F11Nroot1
import ConLecheX86Text.F11Stream1
import ConLecheX86Text.F11Tbl1
import ConLecheX86Text.F1Ind
import ConLecheX86Text.F1Leaf2
import ConLecheX86Text.F8BMemo1
import ConLecheX86Text.F8Tower1
import ConLecheX86Text.F9A2
import ConLecheX86Text.F9Decl2
import ConLecheX86Text.F9PinsC1
import ConLecheX86Text.FrMain2
import ConLecheX86Text.G6b1
import ConLecheX86Text.G6b2
import ConLecheX86Text.G7b1
import ConLecheX86Text.G7c1
import ConLecheX86Text.IbFlags1
import ConLecheX86Text.IbTpd1
import ConLecheX86Text.InstRev3
import ConLecheX86Text.Lps
import ConLecheX86Text.Lvl1
import ConLecheX86Text.Nat4
import ConLecheX86Text.Nat6
import ConLecheX86Text.NatMul1
import ConLecheX86Text.Node1
import ConLecheX86Text.Pa1
import ConLecheX86Text.Pins1b

namespace ConLecheX86.Compose.CutTieC3

set_option maxRecDepth 1000000 in
theorem F11Drv1_ib_block_flags_check_c3 : ConLecheX86.Text.Checker5.fn.ib_block_flags_check = ConLecheX86.Text.F11Drv1.fn.ib_block_flags_check := rfl

set_option maxRecDepth 1000000 in
theorem F11Drv1_ib_check_block_pass_c3 : ConLecheX86.Text.Checker5.fn.ib_check_block_pass = ConLecheX86.Text.F11Drv1.fn.ib_check_block_pass := rfl

set_option maxRecDepth 1000000 in
theorem F11Drv1_ib_member_flags_check_c3 : ConLecheX86.Text.Checker5.fn.ib_member_flags_check = ConLecheX86.Text.F11Drv1.fn.ib_member_flags_check := rfl

set_option maxRecDepth 1000000 in
theorem F11G0_1_ib_alloc_c3 : ConLecheX86.Text.Checker5.fn.ib_alloc = ConLecheX86.Text.F11G0_1.fn.ib_alloc := rfl

set_option maxRecDepth 1000000 in
theorem F11G0_1_ib_name_nodup_c3 : ConLecheX86.Text.Checker5.fn.ib_name_nodup = ConLecheX86.Text.F11G0_1.fn.ib_name_nodup := rfl

set_option maxRecDepth 1000000 in
theorem F11G4T1_ib_class_minor_slot_c3 : ConLecheX86.Text.Checker5.fn.ib_class_minor_slot = ConLecheX86.Text.F11G4T1.fn.ib_class_minor_slot := rfl

set_option maxRecDepth 1000000 in
theorem F11G4_1_ib_rec_k_expected_c3 : ConLecheX86.Text.Checker5.fn.ib_rec_k_expected = ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected := rfl

set_option maxRecDepth 1000000 in
theorem F11G4_1_ib_rule_binds_c3 : ConLecheX86.Text.Checker5.fn.ib_rule_binds = ConLecheX86.Text.F11G4_1.fn.ib_rule_binds := rfl

set_option maxRecDepth 1000000 in
theorem F11G4_1_ib_rule_out_all_c3 : ConLecheX86.Text.Checker5.fn.ib_rule_out_all = ConLecheX86.Text.F11G4_1.fn.ib_rule_out_all := rfl

set_option maxRecDepth 1000000 in
theorem F11IotaRead1_ib_iota_parts_rel_c3 : ConLecheX86.Text.Checker5.fn.ib_iota_parts_rel = ConLecheX86.Text.F11IotaRead1.fn.ib_iota_parts_rel := rfl

set_option maxRecDepth 1000000 in
theorem F11Nest1_ib_nest_state_c3 : ConLecheX86.Text.Checker5.fn.ib_nest_state = ConLecheX86.Text.F11Nest1.fn.ib_nest_state := rfl

set_option maxRecDepth 1000000 in
theorem F1Ind_pv_alls_c3 : ConLecheX86.Text.Checker5.fn.pv_alls = ConLecheX86.Text.F1Ind.fn.pv_alls := rfl

set_option maxRecDepth 1000000 in
theorem F1Ind_pv_flags_c3 : ConLecheX86.Text.Checker5.fn.pv_flags = ConLecheX86.Text.F1Ind.fn.pv_flags := rfl

set_option maxRecDepth 1000000 in
theorem F1Ind_pv_flat_c3 : ConLecheX86.Text.Checker5.fn.pv_flat = ConLecheX86.Text.F1Ind.fn.pv_flat := rfl

set_option maxRecDepth 1000000 in
theorem F1Ind_pv_names_eq_c3 : ConLecheX86.Text.Checker5.fn.pv_names_eq = ConLecheX86.Text.F1Ind.fn.pv_names_eq := rfl

set_option maxRecDepth 1000000 in
theorem F1Ind_pv_nparams_c3 : ConLecheX86.Text.Checker5.fn.pv_nparams = ConLecheX86.Text.F1Ind.fn.pv_nparams := rfl

set_option maxRecDepth 1000000 in
theorem F1Ind_pv_unsafe_c3 : ConLecheX86.Text.Checker5.fn.pv_unsafe = ConLecheX86.Text.F1Ind.fn.pv_unsafe := rfl

set_option maxRecDepth 1000000 in
theorem F8BMemo1_rule_get_c3 : ConLecheX86.Text.Checker5.fn.rule_get = ConLecheX86.Text.F8BMemo1.fn.rule_get := rfl

set_option maxRecDepth 1000000 in
theorem F8Tower1_pm_get_c3 : ConLecheX86.Text.Checker5.fn.pm_get = ConLecheX86.Text.F8Tower1.fn.pm_get := rfl

set_option maxRecDepth 1000000 in
theorem F9A2_basis_names_ok_c3 : ConLecheX86.Text.Checker5.fn.basis_names_ok = ConLecheX86.Text.F9A2.fn.basis_names_ok := rfl

set_option maxRecDepth 1000000 in
theorem F9A2_lps_nodup_c3 : ConLecheX86.Text.Checker5.fn.lps_nodup = ConLecheX86.Text.F9A2.fn.lps_nodup := rfl

set_option maxRecDepth 1000000 in
theorem F9A2_of_reduce_ax_ok_c3 : ConLecheX86.Text.Checker5.fn.of_reduce_ax_ok = ConLecheX86.Text.F9A2.fn.of_reduce_ax_ok := rfl

set_option maxRecDepth 1000000 in
theorem F9A2_pin_cv_ok_c3 : ConLecheX86.Text.Checker5.fn.pin_cv_ok = ConLecheX86.Text.F9A2.fn.pin_cv_ok := rfl

set_option maxRecDepth 1000000 in
theorem F9A2_pin_list_ok_c3 : ConLecheX86.Text.Checker5.fn.pin_list_ok = ConLecheX86.Text.F9A2.fn.pin_list_ok := rfl

set_option maxRecDepth 1000000 in
theorem F9A2_quot_pin_hit_c3 : ConLecheX86.Text.Checker5.fn.quot_pin_hit = ConLecheX86.Text.F9A2.fn.quot_pin_hit := rfl

set_option maxRecDepth 1000000 in
theorem F9Decl2_decl_kind_c3 : ConLecheX86.Text.Checker5.fn.decl_kind = ConLecheX86.Text.F9Decl2.fn.decl_kind := rfl

set_option maxRecDepth 1000000 in
theorem F9PinsC1_pin_matches_c3 : ConLecheX86.Text.Checker5.fn.pin_matches = ConLecheX86.Text.F9PinsC1.fn.pin_matches := rfl

set_option maxRecDepth 1000000 in
theorem IbTpd1_ib_target_params_defeq_c3 : ConLecheX86.Text.Checker5.fn.ib_target_params_defeq = ConLecheX86.Text.IbTpd1.fn.ib_target_params_defeq := rfl

set_option maxRecDepth 1000000 in
theorem Lps_lps_eq_c3 : ConLecheX86.Text.Checker5.fn.lps_eq = ConLecheX86.Text.Lps.fn.lps_eq := rfl

set_option maxRecDepth 1000000 in
theorem Lps_lps_has_c3 : ConLecheX86.Text.Checker5.fn.lps_has = ConLecheX86.Text.Lps.fn.lps_has := rfl

set_option maxRecDepth 1000000 in
theorem Nat4_nat_shl_c3 : ConLecheX86.Text.Checker5.fn.nat_shl = ConLecheX86.Text.Nat4.fn.nat_shl := rfl

set_option maxRecDepth 1000000 in
theorem Nat4_nat_shr_c3 : ConLecheX86.Text.Checker5.fn.nat_shr = ConLecheX86.Text.Nat4.fn.nat_shr := rfl

set_option maxRecDepth 1000000 in
theorem Nat6_nat_mul1add_c3 : ConLecheX86.Text.Checker5.fn.nat_mul1add = ConLecheX86.Text.Nat6.fn.nat_mul1add := rfl

set_option maxRecDepth 1000000 in
theorem Nat6_nat_or_c3 : ConLecheX86.Text.Checker5.fn.nat_or = ConLecheX86.Text.Nat6.fn.nat_or := rfl

set_option maxRecDepth 1000000 in
theorem Nat6_nat_sub_c3 : ConLecheX86.Text.Checker5.fn.nat_sub = ConLecheX86.Text.Nat6.fn.nat_sub := rfl

set_option maxRecDepth 1000000 in
theorem Nat6_nat_xor_c3 : ConLecheX86.Text.Checker5.fn.nat_xor = ConLecheX86.Text.Nat6.fn.nat_xor := rfl

set_option maxRecDepth 1000000 in
theorem NatMul1_nat_mul_c3 : ConLecheX86.Text.Checker5.fn.nat_mul = ConLecheX86.Text.NatMul1.fn.nat_mul := rfl

set_option maxRecDepth 1000000 in
theorem Node1_nat_from_dec_c3 : ConLecheX86.Text.Checker5.fn.nat_from_dec = ConLecheX86.Text.Node1.fn.nat_from_dec := rfl

set_option maxRecDepth 1000000 in
theorem Node1_nat_gcd_limbs_c3 : ConLecheX86.Text.Checker5.fn.nat_gcd_limbs = ConLecheX86.Text.Node1.fn.nat_gcd_limbs := rfl

set_option maxRecDepth 1000000 in
theorem Node1_nat_make_c3 : ConLecheX86.Text.Checker5.fn.nat_make = ConLecheX86.Text.Node1.fn.nat_make := rfl

set_option maxRecDepth 1000000 in
theorem Node1_nat_pow_limbs_c3 : ConLecheX86.Text.Checker5.fn.nat_pow_limbs = ConLecheX86.Text.Node1.fn.nat_pow_limbs := rfl

end ConLecheX86.Compose.CutTieC3
