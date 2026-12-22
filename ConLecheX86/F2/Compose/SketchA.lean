import ConLecheX86Text.Version9
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F11.G4Callees

open X86WP X86WP.Mech X86WP.Heap
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose

set_option maxRecDepth 100000 in
/-- **`cl_entry.s`, the file of the two entries, is a part of the text's code.** -/
theorem f2_cl_entry_infix : ConLecheX86.Text.Version9.fn.cl_entry <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  infix_tree

end ConLecheX86.F2.Compose
