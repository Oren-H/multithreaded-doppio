import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.StepSeeds

set_option maxRecDepth 100000 in
theorem c3_seeds :
    ConLecheX86.Text.F2.fn.ib_class_seeds <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_seeds]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_alloc :
    ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_alloc]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_replace_apps :
    ConLecheX86.Text.F2.fn.ib_replace_apps <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_replace_apps]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_replace_fvars :
    ConLecheX86.Text.F2.fn.ib_replace_fvars <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_replace_fvars]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_app :
    ConLecheX86.Text.Version14.fn.st_mk_app <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_lam :
    ConLecheX86.Text.Version14.fn.st_mk_lam <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_pi :
    ConLecheX86.Text.Version14.fn.st_mk_pi <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_let :
    ConLecheX86.Text.Version14.fn.st_mk_let <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_proj :
    ConLecheX86.Text.Version14.fn.st_mk_proj <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_sort :
    ConLecheX86.Text.Version14.fn.st_mk_sort <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_const :
    ConLecheX86.Text.Version14.fn.st_mk_const <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_fvar :
    ConLecheX86.Text.Version14.fn.st_mk_fvar <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_gen_fix :
    ConLecheX86.Text.Version14.fn.st_gen_fix <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_lzero :
    ConLecheX86.Text.Version14.fn.st_mk_lzero <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_mk_app_n :
    ConLecheX86.Text.Version14.fn.mk_app_n <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem c3_walk_wrap :
    ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.walk_wrap]
  delta ConLecheX86.Text.Version14.code
  infix_tree

end ConLecheX86.F2.Compose.Values.StepSeeds
