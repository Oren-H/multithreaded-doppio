import ConLecheX86.F2.Compose.Placed3.LeqText
import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3_kr_type_get : ConLecheX86.Text.F2.fn.kr_type_get <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.kr_type_get]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_type_put : ConLecheX86.Text.F2.fn.kr_type_put <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.kr_type_put]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_kr_wcore_get : ConLecheX86.Text.F2.fn.kr_wcore_get <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.kr_wcore_get]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_kr_wcore_put : ConLecheX86.Text.Version9.fn.kr_wcore_put <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_x_get : ConLecheX86.Text.F2.fn.kr_x_get <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.kr_x_get]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_kr_x_seen : ConLecheX86.Text.Version9.fn.kr_x_seen <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_kr_x_put : ConLecheX86.Text.Version9.fn.kr_x_put <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lazy_delta : ConLecheX86.Text.Version9.fn.lazy_delta <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lazy_delta_proj : ConLecheX86.Text.F2.fn.lazy_delta_proj <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.lazy_delta_proj]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_lazy_delta_step : ConLecheX86.Text.Version9.fn.lazy_delta_step <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_leaf_guard : ConLecheX86.Text.Version9.fn.leaf_guard <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_leqv_get : ConLecheX86.Text.F2.fn.leqv_get <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.leqv_get]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_leqv_put : ConLecheX86.Text.F2.fn.leqv_put <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.leqv_put]
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_lift_loose : ConLecheX86.Text.Version9.fn.lift_loose <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lit_major_to_ctor : ConLecheX86.Text.Version9.fn.lit_major_to_ctor <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lit_ok : ConLecheX86.Text.Version9.fn.lit_ok <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_lit_shape_ok : ConLecheX86.Text.Version9.fn.lit_shape_ok <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_lps_eq : ConLecheX86.Text.F2.fn.lps_eq <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.lps_eq]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.lps_has]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lps_nodup : ConLecheX86.Text.F2.fn.lps_nodup <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.lps_nodup]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_lvl_equiv : ConLecheX86.Text.Version9.fn.lvl_equiv <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lvl_equiv_list : ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.lvl_equiv_list]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lvl_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: ConLecheX86.Text.Version9.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_leqText

theorem inf3_lvl_simplify : ConLecheX86.Text.F2.fn.lvl_simplify <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.lvl_simplify]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lvl_subst : ConLecheX86.Text.Version9.fn.lvl_subst <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_lvl_zero_where_zero : ConLecheX86.Text.Version9.fn.lvl_zero_where_zero <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lvl_zeroness : ConLecheX86.Text.Version9.fn.lvl_zeroness <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_major_is_proof : ConLecheX86.Text.F2.fn.major_is_proof <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.major_is_proof]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_major_to_ctor : ConLecheX86.Text.Version9.fn.major_to_ctor <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_mk_app_n : ConLecheX86.Text.Version9.fn.mk_app_n <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_nat_and : ConLecheX86.Text.F2.fn.nat_and <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_and]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_big : ConLecheX86.Text.Version9.fn.nat_big <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_binop : ConLecheX86.Text.F2.fn.nat_binop <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_binop]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_cmp : ConLecheX86.Text.F2.fn.nat_cmp <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_cmp]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_divmod : ConLecheX86.Text.F2.fn.nat_divmod <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_divmod]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_from_dec : ConLecheX86.Text.F2.fn.nat_from_dec <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_from_dec]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_gcd_limbs : ConLecheX86.Text.F2.fn.nat_gcd_limbs <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_gcd_limbs]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_nat_make : ConLecheX86.Text.F2.fn.nat_make <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_make]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_mul : ConLecheX86.Text.F2.fn.nat_mul <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_mul]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_mul1add : ConLecheX86.Text.F2.fn.nat_mul1add <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_mul1add]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_nat_op_certify : ConLecheX86.Text.F2.fn.nat_op_certify <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_op_certify]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_op_guard : ConLecheX86.Text.F2.fn.nat_op_guard <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_op_guard]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_nat_or : ConLecheX86.Text.F2.fn.nat_or <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_or]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_pow_limbs : ConLecheX86.Text.F2.fn.nat_pow_limbs <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_pow_limbs]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_shape : ConLecheX86.Text.F2.fn.nat_shape <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_shape]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_shl : ConLecheX86.Text.F2.fn.nat_shl <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_shl]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_shr : ConLecheX86.Text.F2.fn.nat_shr <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_shr]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_sub : ConLecheX86.Text.F2.fn.nat_sub <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_sub]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_nat_succ : ConLecheX86.Text.F2.fn.nat_succ <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_succ]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_nat_view : ConLecheX86.Text.F2.fn.nat_view <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_view]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_xor : ConLecheX86.Text.F2.fn.nat_xor <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.nat_xor]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ovl_pop_to : ConLecheX86.Text.F2.fn.ovl_pop_to <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.ovl_pop_to]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ovl_push : ConLecheX86.Text.F2.fn.ovl_push <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.ovl_push]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_app : ConLecheX86.Text.Version9.fn.pa_app <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pa_bvar : ConLecheX86.Text.F2.fn.pa_bvar <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pa_bvar]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_const : ConLecheX86.Text.Version9.fn.pa_const <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_decl : ConLecheX86.Text.Version9.fn.pa_decl <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_ind : ConLecheX86.Text.Version9.fn.pa_ind <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_ind_build : ConLecheX86.Text.F2.fn.pa_ind_build <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pa_ind_build]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_ind_res : ConLecheX86.Text.Version9.fn.pa_ind_res <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_lam : ConLecheX86.Text.Version9.fn.pa_lam <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pa_let : ConLecheX86.Text.Version9.fn.pa_let <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_limax : ConLecheX86.Text.Version9.fn.pa_limax <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_lmax : ConLecheX86.Text.Version9.fn.pa_lmax <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_pa_lparam : ConLecheX86.Text.Version9.fn.pa_lparam <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_lps : ConLecheX86.Text.Version9.fn.pa_lps <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_lsucc : ConLecheX86.Text.Version9.fn.pa_lsucc <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pa_natval : ConLecheX86.Text.Version9.fn.pa_natval <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_nnum : ConLecheX86.Text.Version9.fn.pa_nnum <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_nstr : ConLecheX86.Text.Version9.fn.pa_nstr <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_pa_pi : ConLecheX86.Text.Version9.fn.pa_pi <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_proj : ConLecheX86.Text.Version9.fn.pa_proj <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_push : ConLecheX86.Text.F2.fn.pa_push <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pa_push]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pa_rlist : ConLecheX86.Text.Version9.fn.pa_rlist <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_sort : ConLecheX86.Text.Version9.fn.pa_sort <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pa_strval : ConLecheX86.Text.F2.fn.pa_strval <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pa_strval]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_pf_nat : ConLecheX86.Text.Version9.fn.pf_nat <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pg_ind : ConLecheX86.Text.F2.fn.pg_ind <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pg_ind]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pg_meta : ConLecheX86.Text.Version9.fn.pg_meta <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pi_bool : ConLecheX86.Text.Version9.fn.pi_bool <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pi_desc : ConLecheX86.Text.F2.fn.pi_desc <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pi_desc]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pi_key : ConLecheX86.Text.Version9.fn.pi_key <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_pi_natlist : ConLecheX86.Text.Version9.fn.pi_natlist <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pi_obj : ConLecheX86.Text.Version9.fn.pi_obj <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pi_objlist : ConLecheX86.Text.Version9.fn.pi_objlist <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pi_residual : ConLecheX86.Text.F2.fn.pi_residual <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pi_residual]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pi_validate : ConLecheX86.Text.F2.fn.pi_validate <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pi_validate]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pilot_nat_add : ConLecheX86.Text.F2.fn.pilot_nat_add <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pilot_nat_add]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_pin_eq : ConLecheX86.Text.F2.fn.pin_eq <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pin_eq]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pin_list_ok : ConLecheX86.Text.F2.fn.pin_list_ok <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pin_list_ok]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pin_matches : ConLecheX86.Text.F2.fn.pin_matches <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pin_matches]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pin_term_guard : ConLecheX86.Text.F2.fn.pin_term_guard <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pin_term_guard]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pm_get : ConLecheX86.Text.F2.fn.pm_get <:+: ConLecheX86.Text.Version9.code := by
  rw [← ConLecheX86.Carry.Tie.pm_get]
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3
