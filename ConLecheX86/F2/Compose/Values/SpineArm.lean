import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86.F2.Compose.Placed3.LeqText
import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.SpineArm

set_option maxRecDepth 100000 in
theorem p3_lvl_equiv_list :
    ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.lvl_equiv_list]
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_lvl_equiv :
    ConLecheX86.Text.Version26.fn.lvl_equiv <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

theorem p3_lvl_leq :
    ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: ConLecheX86.Text.Version26.code := ConLecheX86.F2.Compose.Placed3.inf3_leqText

set_option maxRecDepth 100000 in
theorem p3_lvl_simplify :
    ConLecheX86.Text.F2.fn.lvl_simplify <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.lvl_simplify]
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_lvl_subst :
    ConLecheX86.Text.Version26.fn.lvl_subst_m <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_st_mk_lzero :
    ConLecheX86.Text.Version26.fn.st_mk_lzero <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_st_mk_lsucc :
    ConLecheX86.Text.Version26.fn.st_mk_lsucc <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_st_mk_lmax :
    ConLecheX86.Text.Version26.fn.st_mk_lmax <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_st_mk_limax :
    ConLecheX86.Text.Version26.fn.st_mk_limax <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_leqv_get :
    ConLecheX86.Text.F2.fn.leqv_get <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.leqv_get]
  delta ConLecheX86.Text.Version26.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p3_leqv_put :
    ConLecheX86.Text.F2.fn.leqv_put <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.leqv_put]
  delta ConLecheX86.Text.Version26.code
  infix_tree

end ConLecheX86.F2.Compose.Values.SpineArm
