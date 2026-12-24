import ConLecheX86.F2.Prove.F11.Strict.CoreLaw
import ConLecheX86.F2.Prove.F11.Strict.Raw
import ConLecheX86.F2.Prove.F11.Strict.Fns
import ConLecheX86.F2.Prove.Head.KnotB

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F11.Strict
open ConLecheX86.F2.Prove.F11.Strict

namespace ConLecheX86.F2.Prove.Head

/-- The machine's routines, over a knot that has the law. -/
theorem stFns_wmF (fe : EnvV) (e : Bool) {K : KnotH} (hK : StKnot K) : Defeq.StFns (wmF fe e K) :=
  Fns.stFns_wmC (Raw.st_lrH fe) Raw.st_askRawM hK

/-- **The bodies of the checker's knot have the law.** -/
theorem stBodies_Km (L2 : Lim2) (fe : EnvV) : StBodies (knotBodiesF2 L2 fe) :=
  Defeq.stBodies_headBodies L2 wmF fe (fun e _ hK => stFns_wmF fe e hK) (Raw.st_lrH fe) Raw.stRaw_rawF

/-- **The checker's knot has the law**, at every level and in both towers. -/
theorem stKnot_Km (L2 : Lim2) (fe : EnvV) (f : Nat) (e : Bool) : StKnot (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e) :=
  Knot.st_knotH L2 fe (stBodies_Km L2 fe) f e

/-- **The core's seven questions owe the flag nothing.** -/
theorem knotLaw (L2 : Lim2) : KnotLawF2 L2 (knotBodiesF2 L2) := CoreLaw.knotLaw_of L2 (stBodies_Km L2)

end ConLecheX86.F2.Prove.Head
