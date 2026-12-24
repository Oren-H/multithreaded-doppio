import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Head.FnsLaws
import ConLecheX86.F2.Prove.Head.LrHKeep
import ConLecheX86.F2.Prove.Head.RawFKeep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F7.InstLr (lrH)

namespace ConLecheX86.F2.Prove.Head

/-- The machine's routines, over a knot that keeps the law. -/
theorem fnsKeepX_wmF (fe : EnvV) (e : Bool) (k : KnotH) (hK : KnotKeepsX k) : ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.FnsKeepX (wmF fe e k) :=
  fnsKeepX_wmC (kExtKeep_lrH fe) kExtKeep_askRawM hK

/-- **The bodies of the checker's knot.** -/
theorem bodiesKeepX_Km (L2 : Lim2) (fe : EnvV) : BodiesKeepX (knotBodiesF2 L2 fe) :=
  ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.bodiesKeepX_headBodies L2 wmF fe (fun e K hK => fnsKeepX_wmF fe e K hK) (kExtKeep_lrH fe) rawKeepX_rawF

/-- **The checker's knot**, at every level and in both towers. -/
theorem knotKeepsX_Km (L2 : Lim2) (fe : EnvV) (f : Nat) (e : Bool) : KnotKeepsX (knotHF2 L2 fe (knotBodiesF2 L2 fe) f e) :=
  ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.knotKeepsX_headBodies L2 wmF fe (fun e K hK => fnsKeepX_wmF fe e K hK) (kExtKeep_lrH fe) rawKeepX_rawF f e

end ConLecheX86.F2.Prove.Head
