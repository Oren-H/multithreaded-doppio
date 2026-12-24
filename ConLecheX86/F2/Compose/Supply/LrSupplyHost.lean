import ConLecheX86.F2.Compose.Supply.LrSupply
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Compose.HostOf

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Placed3

namespace ConLecheX86.F2.Compose.Supply.LrSupply

set_option maxRecDepth 8192 in
/-- `wm_lv` stands in `wm_run.s` behind the 41 directives of `wm_force`. -/
theorem lv_in_wm_run : ConLecheX86.F2.Prove.Walk.WmLv.code <:+: ConLecheX86.Text.Version37.fn.wm_run :=
  ⟨ConLecheX86.Text.Version37.fn.wm_run.take 41, ConLecheX86.Text.Version37.fn.wm_run.drop 53, by rfl⟩

/-- **The placements, from the host of the whole text.** -/
theorem places_of_host {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] : Places where
  lr := HostOf.placed (ro := ro) inf3_inst_lr
  lv := HostOf.placed (ro := ro) (lv_in_wm_run.trans inf3_wm_run)
  ilp := HostOf.placed (ro := ro) inf3_inst_lparams
  ilpx := HostOf.placed (ro := ro) inf3_inst_lparams_x
  subst := HostOf.placed (ro := ro) inf3_lvl_subst
  app := HostOf.placed (ro := ro) inf3_st_mk_app
  far := HostOf.placed (ro := ro) inf3_st_app_far
  low := HostOf.placed (ro := ro) inf3_inst_low
  lam := HostOf.placed (ro := ro) inf3_st_mk_lam
  pi := HostOf.placed (ro := ro) inf3_st_mk_pi
  bvar := HostOf.placed (ro := ro) inf3_st_mk_bvar
  letE := HostOf.placed (ro := ro) inf3_st_mk_let
  proj := HostOf.placed (ro := ro) inf3_st_mk_proj
  sort := HostOf.placed (ro := ro) inf3_st_mk_sort
  const := HostOf.placed (ro := ro) inf3_st_mk_const
  fvar := HostOf.placed (ro := ro) inf3_st_mk_fvar
  llist := HostOf.placed (ro := ro) inf3_st_mk_llist
  lsucc := HostOf.placed (ro := ro) inf3_st_mk_lsucc
  lmax := HostOf.placed (ro := ro) inf3_st_mk_lmax
  limax := HostOf.placed (ro := ro) inf3_st_mk_limax
  genFix := HostOf.placed (ro := ro) inf3_st_gen_fix
  wrap := HostOf.placed (ro := ro) inf3_walk_wrap
  zero := HostOf.placed (ro := ro) inf3_cap_zero_side
  keep := HostOf.placed (ro := ro) inf3_walk_keep
  deep := HostOf.placed (ro := ro) inf3_walk_deep
  spine := HostOf.placed (ro := ro) inf3_inst_rev_q
  was := HostOf.placed (ro := ro) inf3_walk_was
  back := HostOf.placed (ro := ro) inf3_walk_back

end ConLecheX86.F2.Compose.Supply.LrSupply
