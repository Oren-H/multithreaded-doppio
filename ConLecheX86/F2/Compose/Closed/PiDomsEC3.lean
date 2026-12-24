import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F11.PiDomsProofE
import ConLecheX86.F2.Prove.F11.PiDomsProofEText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed

section PiDomsWithEC

namespace PiDomsEC3

set_option maxRecDepth 100000 in
theorem f2_walk_wrap_infix : ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.Carry.Tie.walk_wrap]
  delta ConLecheX86.Text.Version37.code; infix_tree

end PiDomsEC3

end PiDomsWithEC

namespace PiDomsEC3

end PiDomsEC3

end ConLecheX86.F2.Compose.Closed
