import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3C16
open_if_ns ConLecheX86.Compose

open ConLecheX86.Compose.Placed3

theorem inf3_ps_str : ConLecheX86.Text.Version14.fn.ps_str <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_res_walk : ConLecheX86.Text.Version14.fn.res_walk <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_gen_fix : ConLecheX86.Text.Version14.fn.st_gen_fix <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_gen_var : ConLecheX86.Text.Version14.fn.st_gen_var <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_intern_str : ConLecheX86.Text.F2.fn.st_intern_str <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_intern_str]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_app : ConLecheX86.Text.Version14.fn.st_mk_app <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_bignat : ConLecheX86.Text.F2.fn.st_mk_bignat <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_bignat]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_bvar : ConLecheX86.Text.F2.fn.st_mk_bvar <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_bvar]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_const : ConLecheX86.Text.Version14.fn.st_mk_const <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_fvar : ConLecheX86.Text.Version14.fn.st_mk_fvar <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_lam : ConLecheX86.Text.Version14.fn.st_mk_lam <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_let : ConLecheX86.Text.Version14.fn.st_mk_let <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_limax : ConLecheX86.Text.Version14.fn.st_mk_limax <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_llist : ConLecheX86.Text.Version14.fn.st_mk_llist <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_lmax : ConLecheX86.Text.Version14.fn.st_mk_lmax <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_lparam]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_lsucc : ConLecheX86.Text.Version14.fn.st_mk_lsucc <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_lzero : ConLecheX86.Text.Version14.fn.st_mk_lzero <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_nanon : ConLecheX86.Text.F2.fn.st_mk_nanon <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_nanon]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_natlit : ConLecheX86.Text.Version14.fn.st_mk_natlit <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_nnum : ConLecheX86.Text.F2.fn.st_mk_nnum <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_nnum]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_nstr : ConLecheX86.Text.Version14.fn.st_mk_nstr <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_pi : ConLecheX86.Text.Version14.fn.st_mk_pi <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_proj : ConLecheX86.Text.Version14.fn.st_mk_proj <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_sort : ConLecheX86.Text.Version14.fn.st_mk_sort <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_strlit : ConLecheX86.Text.F2.fn.st_mk_strlit <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_strlit]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_std_axiom_ok : ConLecheX86.Text.F2.fn.std_axiom_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.std_axiom_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_subst_const0 : ConLecheX86.Text.Version14.fn.subst_const0 <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_subst_const_all : ConLecheX86.Text.F2.fn.subst_const_all <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.subst_const_all]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_trust_compiler_ok : ConLecheX86.Text.F2.fn.trust_compiler_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.trust_compiler_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_lm_get : ConLecheX86.Text.F2.fn.lm_get <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.lm_get]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_lm_put : ConLecheX86.Text.F2.fn.lm_put <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.lm_put]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3C16
