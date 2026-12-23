import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3C16
open_if_ns ConLecheX86.Compose

open ConLecheX86.Compose.Placed3

theorem inf3_check_constant_val : ConLecheX86.Text.F2.fn.check_constant_val <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.check_constant_val]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_decl_arms : ConLecheX86.Text.Version14.fn.decl_arms <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_decl_kind : ConLecheX86.Text.F2.fn.decl_kind <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.decl_kind]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_div_mod_pin : ConLecheX86.Text.F2.fn.div_mod_pin <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.div_mod_pin]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_dm_cert_check : ConLecheX86.Text.F2.fn.dm_cert_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.dm_cert_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_dm_cert_guard : ConLecheX86.Text.F2.fn.dm_cert_guard <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.dm_cert_guard]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_dm_tp_check : ConLecheX86.Text.F2.fn.dm_tp_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.dm_tp_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_dm_tp_guard : ConLecheX86.Text.F2.fn.dm_tp_guard <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.dm_tp_guard]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_find]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_env_install_block : ConLecheX86.Text.F2.fn.env_install_block <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_block]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_env_lit_res : ConLecheX86.Text.Version14.fn.env_lit_res <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.has_loose_bvar]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3C16
