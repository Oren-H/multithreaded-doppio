import ConLecheX86Text.Version37
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Compose.ValuesC16

open Kraken.X64.Parser

structure PinsParts (code : Program) : Prop where
  pn_lit : ConLecheX86.Text.F2.fn.pn_lit <:+: code
  pn_str : ConLecheX86.Text.F2.fn.pn_str <:+: code
  pn_sarr : ConLecheX86.Text.F2.fn.pn_sarr <:+: code
  pn_ref : ConLecheX86.Text.F2.fn.pn_ref <:+: code
  pn_idname : ConLecheX86.Text.F2.fn.pn_idname <:+: code
  pn_entry : ConLecheX86.Text.F2.fn.pn_entry <:+: code
  pn_blob : ConLecheX86.Text.Version37.fn.pn_blob <:+: code
  pn_op : ConLecheX86.Text.F2.fn.pn_op <:+: code
  pn_dump : ConLecheX86.Text.Version37.fn.pn_dump <:+: code
  ps_nat : ConLecheX86.Text.Version37.fn.ps_nat <:+: code
  ps_str : ConLecheX86.Text.Version37.fn.ps_str <:+: code
  st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code
  st_gen_var : ConLecheX86.Text.Version37.fn.st_gen_var <:+: code
  st_intern_str : ConLecheX86.Text.Version37.fn.st_intern_str <:+: code
  st_mk_nanon : ConLecheX86.Text.F2.fn.st_mk_nanon <:+: code
  st_mk_lzero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code
  st_mk_nstr : ConLecheX86.Text.Version37.fn.st_mk_nstr <:+: code
  st_mk_lsucc : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code
  st_mk_lmax : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code
  st_mk_limax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code
  st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: code
  st_mk_nnum : ConLecheX86.Text.F2.fn.st_mk_nnum <:+: code
  st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code
  st_app_far : ConLecheX86.Text.Version37.fn.st_app_far <:+: code
  inst_low : ConLecheX86.Text.Version37.fn.inst_low <:+: code
  st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code
  st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code
  st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code
  st_mk_llist : ConLecheX86.Text.Version37.fn.st_mk_llist <:+: code
  st_mk_sort : ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code
  st_mk_const : ConLecheX86.Text.Version37.fn.st_mk_const <:+: code
  st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code
  st_mk_natlit : ConLecheX86.Text.Version37.fn.st_mk_natlit <:+: code
  st_mk_strlit : ConLecheX86.Text.F2.fn.st_mk_strlit <:+: code
  st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code
  st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code

end ConLecheX86.F2.Compose.ValuesC16
