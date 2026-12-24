import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.F9.LpModel
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

/-- The child the text reads from the low half of word `h + 1` (its first call). -/
def kid1 : Node → Handle
  | .e (.app f _) => f | .e (.lam t _) => t | .e (.forallE t _) => t | .e (.letE t _ _) => t
  | .e (.sort u) => u | .l (.succ u) => u | .l (.max u _) => u | .l (.imax u _) => u | _ => 0

/-- The child the text reads from the high half of word `h + 1` (`lp_go__second`). -/
def kid2 : Node → Handle
  | .e (.app _ a) => a | .e (.lam _ b) => b | .e (.forallE _ b) => b | .e (.letE _ w _) => w
  | .e (.const _ us) => us | .e (.fvar _ ty) => ty | .e (.proj _ _ e) => e
  | .l (.max _ w) => w | .l (.imax _ w) => w | _ => 0

/-- The child the text reads from the low half of word `h + 3` (a `let`'s body). -/
def kid3 : Node → Handle
  | .e (.letE _ _ b) => b | _ => 0

/-- The answer still to come at `lp_go__second`: a `let`'s value and body, otherwise the second child. -/
def rest2 (ans : Handle → Option Bool) : Node → Option Bool
  | .e (.letE _ w b) => andA (ans w) (ans b)
  | v => ans (kid2 v)

variable [XHost]

end ConLecheX86.Prove.F9.Lp
