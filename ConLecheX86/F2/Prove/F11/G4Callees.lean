import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4Callees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11

variable [XHost]

variable (T : TierI)

def ccvIC (nc : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.CcvA) :=
  ibC T (ConLecheX86.Prove.F11.ccvSig nc) (fun x fe => T.I.checkConstantVal fe x.cv x.aO x.aR x.aS)

omit [XHost] in
theorem IGeom.refl (x : ConLecheX86.F2.Prove.F7.KImg T.V) : IGeom T x x :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

omit [XHost] in
theorem IGeom.trans {a b c : ConLecheX86.F2.Prove.F7.KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) :
    IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

end ConLecheX86.F2.Prove.F11
