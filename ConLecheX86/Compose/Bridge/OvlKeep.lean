import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.EnvKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Compose.Bridge

/-- **The keep of the environment's prefix from the native post's words**: `EnvGeom` gives the two bases, the four equalities give the words and the tops. -/
theorem envPfxKeep_of_geom_eq {e e' : ConLecheX86.Prove.Env.EnvImg}
    (hg : ConLecheX86.Prove.Env.EnvGeom e e') (hews : e'.ews = e.ews) (het : e'.et = e.et)
    (hrws : e'.rws = e.rws) (hrt : e'.rt = e.rt) : Nest.EnvPfxKeep e e' :=
  ⟨hg.1, Nat.le_of_eq het.symm, fun _ _ => by rw [hews], hg.2.2.2.2.2.2.1, Nat.le_of_eq hrt.symm,
    fun _ _ => by rw [hrws]⟩

section Bridges

variable [XHost]

end Bridges

end ConLecheX86.Compose.Bridge
