import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Values.PartPinsC16
import ConLecheX86.F2.Compose.Values.PinsC16Of
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.PinsC3C16

open ConLecheX86.Compose.Placed3 (inf_l inf_r)

theorem inf_pn_lit : ConLecheX86.Text.F2.fn.pn_lit <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_lit]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_pn_str : ConLecheX86.Text.F2.fn.pn_str <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_str]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_pn_sarr : ConLecheX86.Text.F2.fn.pn_sarr <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_sarr]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_pn_ref : ConLecheX86.Text.F2.fn.pn_ref <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_ref]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf_pn_idname : ConLecheX86.Text.F2.fn.pn_idname <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_idname]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf_pn_entry : ConLecheX86.Text.F2.fn.pn_entry <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_entry]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_pn_blob : ConLecheX86.Text.Version30.fn.pn_blob <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf_pn_op : ConLecheX86.Text.F2.fn.pn_op <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.pn_op]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf_pn_dump : ConLecheX86.Text.Version30.fn.pn_dump <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_ps_nat : ConLecheX86.Text.Version30.fn.ps_nat <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_ps_str : ConLecheX86.Text.Version30.fn.ps_str <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf_st_gen_fix : ConLecheX86.Text.Version30.fn.st_gen_fix <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_st_gen_var : ConLecheX86.Text.Version30.fn.st_gen_var <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_st_intern_str : ConLecheX86.Text.Version30.fn.st_intern_str <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_nanon : ConLecheX86.Text.F2.fn.st_mk_nanon <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_nanon]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_lzero : ConLecheX86.Text.Version30.fn.st_mk_lzero <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_nstr : ConLecheX86.Text.Version30.fn.st_mk_nstr <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf_st_mk_lsucc : ConLecheX86.Text.Version30.fn.st_mk_lsucc <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_lmax : ConLecheX86.Text.Version30.fn.st_mk_lmax <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf_st_mk_limax : ConLecheX86.Text.Version30.fn.st_mk_limax <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_lparam]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_nnum : ConLecheX86.Text.F2.fn.st_mk_nnum <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_nnum]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_app : ConLecheX86.Text.Version30.fn.st_mk_app <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_lam : ConLecheX86.Text.Version30.fn.st_mk_lam <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_pi : ConLecheX86.Text.Version30.fn.st_mk_pi <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_bvar : ConLecheX86.Text.F2.fn.st_mk_bvar <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_bvar]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_llist : ConLecheX86.Text.Version30.fn.st_mk_llist <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_sort : ConLecheX86.Text.Version30.fn.st_mk_sort <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_const : ConLecheX86.Text.Version30.fn.st_mk_const <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf_st_mk_fvar : ConLecheX86.Text.Version30.fn.st_mk_fvar <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_natlit : ConLecheX86.Text.Version30.fn.st_mk_natlit <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_st_mk_strlit : ConLecheX86.Text.F2.fn.st_mk_strlit <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_strlit]
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf_st_mk_let : ConLecheX86.Text.Version30.fn.st_mk_let <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf_st_mk_proj : ConLecheX86.Text.Version30.fn.st_mk_proj <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem pinsParts_c3c16 : ConLecheX86.F2.Compose.ValuesC16.PinsParts ConLecheX86.Text.Version30.code where
  pn_lit := inf_pn_lit
  pn_str := inf_pn_str
  pn_sarr := inf_pn_sarr
  pn_ref := inf_pn_ref
  pn_idname := inf_pn_idname
  pn_entry := inf_pn_entry
  pn_blob := inf_pn_blob
  pn_op := inf_pn_op
  pn_dump := inf_pn_dump
  ps_nat := inf_ps_nat
  ps_str := inf_ps_str
  st_gen_fix := inf_st_gen_fix
  st_gen_var := inf_st_gen_var
  st_intern_str := inf_st_intern_str
  st_mk_nanon := inf_st_mk_nanon
  st_mk_lzero := inf_st_mk_lzero
  st_mk_nstr := inf_st_mk_nstr
  st_mk_lsucc := inf_st_mk_lsucc
  st_mk_lmax := inf_st_mk_lmax
  st_mk_limax := inf_st_mk_limax
  st_mk_lparam := inf_st_mk_lparam
  st_mk_nnum := inf_st_mk_nnum
  st_mk_app := inf_st_mk_app
  st_app_far := ConLecheX86.F2.Compose.Placed3.inf3_st_app_far
  inst_low := ConLecheX86.F2.Compose.Placed3.inf3_inst_low
  st_mk_lam := inf_st_mk_lam
  st_mk_pi := inf_st_mk_pi
  st_mk_bvar := inf_st_mk_bvar
  st_mk_llist := inf_st_mk_llist
  st_mk_sort := inf_st_mk_sort
  st_mk_const := inf_st_mk_const
  st_mk_fvar := inf_st_mk_fvar
  st_mk_natlit := inf_st_mk_natlit
  st_mk_strlit := inf_st_mk_strlit
  st_mk_let := inf_st_mk_let
  st_mk_proj := inf_st_mk_proj

end ConLecheX86.F2.Compose.Values.PinsC3C16
