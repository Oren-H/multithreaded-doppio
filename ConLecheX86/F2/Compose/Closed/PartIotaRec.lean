import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.Values.PartF7Shared
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Compose.Bridge.Inst1MKnot
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.FnzTop
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Compose.Closed.Part292d
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBModel
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.F7.DefeqListBridge
import ConLecheX86.F2.Prove.F7.IotaIndexOk
import ConLecheX86.F2.Prove.F7.PiResidual
import ConLecheX86.F2.Prove.F7.KnotRefl

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed.PartIotaRec

/-- **The texts `IotaRecOut` reads**, as plain infix facts of the host's text `code`. -/
structure IotaRecPlaced (code : Program) : Prop where
  ct : ConLecheX86.Text.Version14.fn.const_ty_at <:+: code
  ef : ConLecheX86.Text.F2.fn.env_find <:+: code
  cg : ConLecheX86.Text.F2.fn.kr_ctty_get <:+: code
  vg : ConLecheX86.Text.F2.fn.kr_ctval_get <:+: code
  cp : ConLecheX86.Text.F2.fn.kr_ctty_put <:+: code
  vp : ConLecheX86.Text.F2.fn.kr_ctval_put <:+: code
  ilp : ConLecheX86.Text.Version14.fn.inst_lparams <:+: code
  ap : ConLecheX86.Text.Version14.fn.st_mk_app <:+: code
  la : ConLecheX86.Text.Version14.fn.st_mk_lam <:+: code
  pi : ConLecheX86.Text.Version14.fn.st_mk_pi <:+: code
  bv : ConLecheX86.Text.F2.fn.st_mk_bvar <:+: code
  le : ConLecheX86.Text.Version14.fn.st_mk_let <:+: code
  pr : ConLecheX86.Text.Version14.fn.st_mk_proj <:+: code
  wr : ConLecheX86.Text.F2.fn.walk_wrap <:+: code
  so : ConLecheX86.Text.Version14.fn.st_mk_sort <:+: code
  co : ConLecheX86.Text.Version14.fn.st_mk_const <:+: code
  fv : ConLecheX86.Text.Version14.fn.st_mk_fvar <:+: code
  gf : ConLecheX86.Text.Version14.fn.st_gen_fix <:+: code
  gv : ConLecheX86.Text.Version14.fn.st_gen_var_ls <:+: code
  ll : ConLecheX86.Text.Version14.fn.st_mk_llist <:+: code
  su : ConLecheX86.Text.Version14.fn.lvl_subst <:+: code
  ls : ConLecheX86.Text.Version14.fn.st_mk_lsucc <:+: code
  lm : ConLecheX86.Text.Version14.fn.st_mk_lmax <:+: code
  li : ConLecheX86.Text.Version14.fn.st_mk_limax <:+: code
  lz : ConLecheX86.Text.Version14.fn.st_mk_lzero <:+: code
  lp : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: code
  eqv : ConLecheX86.Text.Version14.fn.lvl_equiv <:+: code
  lsimp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code
  lleq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code
  zero : ConLecheX86.Text.Version14.fn.lvl_zeroness <:+: code
  get : ConLecheX86.Text.F2.fn.leqv_get <:+: code
  put : ConLecheX86.Text.F2.fn.leqv_put <:+: code
  im : ConLecheX86.Text.Version14.fn.inst_rev_m <:+: code
  im5 : ConLecheX86.Text.Version14.fn.inst_rev_m <:+: code
  hlb : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code
  wsc : ConLecheX86.Text.Version14.fn.wscoped <:+: code
  rba : ConLecheX86.Text.F2.fn.rule_body_at <:+: code
  rg : ConLecheX86.Text.F2.fn.rule_get <:+: code
  rp : ConLecheX86.Text.F2.fn.rule_put <:+: code
  ins : ConLecheX86.Text.F2.fn.inst_spine <:+: code
  ca : ConLecheX86.Text.F2.fn.iota_case_at <:+: code
  cf : ConLecheX86.Text.F2.fn.iota_certs_full <:+: code
  io : ConLecheX86.Text.F2.fn.iota_index_ok <:+: code
  pres : ConLecheX86.Text.F2.fn.pi_residual <:+: code
  il : ConLecheX86.Text.F2.fn.inst_list <:+: code
  sp : ConLecheX86.Text.F2.fn.spine <:+: code
  dl : ConLecheX86.Text.Version14.fn.defeq_list <:+: code
  fnz : ConLecheX86.Text.Version14.fn.former_never_zero <:+: code
  fsl : ConLecheX86.Text.F2.fn.former_sort_loop <:+: code

theorem iotaRecPlaced_c3 : IotaRecPlaced ConLecheX86.Text.Version14.code where
  ct := ConLecheX86.F2.Compose.Placed3.inf3_const_ty_at
  ef := ConLecheX86.F2.Compose.Placed3.inf3_env_find
  cg := ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_get
  vg := ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_get
  cp := ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_put
  vp := ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_put
  ilp := ConLecheX86.F2.Compose.Placed3.inf3_inst_lparams
  ap := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  la := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  pi := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  bv := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  le := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  pr := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  wr := ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  so := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  co := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  fv := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  gf := ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  gv := ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  ll := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  su := ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  ls := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  lm := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  li := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  lz := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  lp := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  eqv := ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
  lsimp := ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
  lleq := ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
  zero := ConLecheX86.F2.Compose.Placed3.inf3_lvl_zeroness
  get := ConLecheX86.F2.Compose.Placed3.inf3_leqv_get
  put := ConLecheX86.F2.Compose.Placed3.inf3_leqv_put
  im := ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  im5 := ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  hlb := ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar
  wsc := ConLecheX86.F2.Compose.Placed3.inf3_wscoped
  rba := ConLecheX86.F2.Compose.Placed3.inf3_rule_body_at
  rg := ConLecheX86.F2.Compose.Placed3.inf3_rule_get
  rp := ConLecheX86.F2.Compose.Placed3.inf3_rule_put
  ins := ConLecheX86.F2.Compose.Placed3.inf3_inst_spine
  ca := ConLecheX86.F2.Compose.Placed3.inf3_iota_case_at
  cf := ConLecheX86.F2.Compose.Placed3.inf3_iota_certs_full
  io := ConLecheX86.F2.Compose.Placed3.inf3_iota_index_ok
  pres := ConLecheX86.F2.Compose.Placed3.inf3_pi_residual
  il := ConLecheX86.F2.Compose.Placed3.inf3_inst_list
  sp := ConLecheX86.F2.Compose.Placed3.inf3_spine
  dl := ConLecheX86.F2.Compose.Placed3.inf3_defeq_list
  fnz := ConLecheX86.F2.Compose.Placed3.inf3_former_never_zero
  fsl := ConLecheX86.F2.Compose.Placed3.inf3_former_sort_loop

/-- **The further texts `prepare_major` and `iota_rec` read** (beyond `IotaRecPlaced`). -/
structure IotaRecMore (code : Program) : Prop where
  m2c : ConLecheX86.Text.Version14.fn.major_to_ctor <:+: code
  lmc : ConLecheX86.Text.Version14.fn.lit_major_to_ctor <:+: code
  lg : ConLecheX86.Text.Version14.fn.leaf_guard <:+: code
  pi : ConLecheX86.Text.F2.fn.proof_irrel <:+: code
  mkn : ConLecheX86.Text.Version14.fn.mk_app_n <:+: code
  nl : ConLecheX86.Text.Version14.fn.st_mk_natlit <:+: code
  bn : ConLecheX86.Text.F2.fn.st_mk_bignat <:+: code
  lit : ConLecheX86.Text.Version14.fn.lit_ok <:+: code
  slc : ConLecheX86.Text.F2.fn.str_lit_to_ctor <:+: code
  mip : ConLecheX86.Text.F2.fn.major_is_proof <:+: code
  pw : ConLecheX86.Text.Version14.fn.prop_pw <:+: code
  ipt : ConLecheX86.Text.F2.fn.is_prop_type <:+: code
  eft : ConLecheX86.Text.F2.fn.env_find_table <:+: code
  ir : ConLecheX86.Text.Version14.fn.iota_rec <:+: code
  pm : ConLecheX86.Text.Version14.fn.prepare_major <:+: code

/-- The further texts at the whole text. -/
theorem iotaRecMore_c3 : IotaRecMore ConLecheX86.Text.Version14.code where
  m2c := ConLecheX86.F2.Compose.Placed3.inf3_major_to_ctor
  lmc := ConLecheX86.F2.Compose.Placed3.inf3_lit_major_to_ctor
  lg := ConLecheX86.F2.Compose.Placed3.inf3_leaf_guard
  pi := ConLecheX86.F2.Compose.Placed3.inf3_proof_irrel
  mkn := ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  nl := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  bn := ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  lit := ConLecheX86.F2.Compose.Placed3.inf3_lit_ok
  slc := ConLecheX86.F2.Compose.Placed3.inf3_str_lit_to_ctor
  mip := ConLecheX86.F2.Compose.Placed3.inf3_major_is_proof
  pw := ConLecheX86.F2.Compose.Placed3.inf3_prop_pw
  ipt := ConLecheX86.F2.Compose.Placed3.inf3_is_prop_type
  eft := ConLecheX86.F2.Compose.Placed3.inf3_env_find_table
  ir := ConLecheX86.F2.Compose.Placed3.inf3_iota_rec
  pm := ConLecheX86.F2.Compose.Placed3.inf3_prepare_major

end ConLecheX86.F2.Compose.Closed.PartIotaRec

namespace ConLecheX86.F2.Compose.Closed.PartIotaRec

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

section
variable [XHost] {V : ConLecheX86.F2.Compose.Views}

end

end ConLecheX86.F2.Compose.Closed.PartIotaRec
