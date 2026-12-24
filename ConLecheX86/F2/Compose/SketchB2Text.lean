import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.SketchB2
import ConLecheX86.Carry.Tie

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)

namespace ConLecheX86.F2.Compose.B

set_option maxRecDepth 100000 in
theorem f2_cl_reject_infix : ConLecheX86.Text.F2.fn.cl_reject <:+: ConLecheX86.Text.Version29.code := by
  rw [← ConLecheX86.Carry.Tie.cl_reject]
  delta ConLecheX86.Text.Version29.code
  infix_tree

set_option maxRecDepth 100000 in
theorem f2_cl_decline_infix : ConLecheX86.Text.F2.fn.cl_decline <:+: ConLecheX86.Text.Version29.code := by
  rw [← ConLecheX86.Carry.Tie.cl_decline]
  delta ConLecheX86.Text.Version29.code
  infix_tree

set_option maxRecDepth 100000 in
theorem f2_cl_exhausted_infix : ConLecheX86.Text.Version29.fn.cl_exhausted <:+: ConLecheX86.Text.Version29.code := by
  delta ConLecheX86.Text.Version29.code
  infix_tree

end ConLecheX86.F2.Compose.B
