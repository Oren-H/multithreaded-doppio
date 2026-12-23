import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.NSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## `ib_target_major_nfs` -/

namespace MajorNfs

open_if_ns ConLecheX86.Prove.F11.G4T.MajorNfs
/-- The model: M4b's `targetMajorNfs` at `T.I`, the class's `(pfvs, us, ds, ctors)` read off its TMAJ. -/
noncomputable def model (T : TierI) (a : ConLecheX86.Prove.F11.G4T.MajorNfs.Args) (fe : EnvV) : RM (List NestCtorNf) :=
  @targetMajorNfsF2 RState T.I a.mode fe a.p a.fts a.M.pfvs a.M.lvls a.M.ds a.M.ctors a.es

variable [XHost]

noncomputable def majorNfsC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.MajorNfs.Args) := ibC T (ConLecheX86.Prove.F11.G4T.MajorNfs.sig nd) (model T)

end MajorNfs

/-! ## `ib_class_fields_of` -/

namespace FieldsOf

open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
/-- The model: M4b's `classFieldsOf p ihs 0 fvs` at `T.I`. -/
def model (T : TierI) (a : ConLecheX86.Prove.F11.G4T.FieldsOf.Args) (_fe : EnvV) : RM (List ClassField) :=
  @classFieldsOf RState T.I a.p a.ihs 0 a.fvs

variable [XHost]

def fieldsOfC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.FieldsOf.Args) := ibC T (ConLecheX86.Prove.F11.G4T.FieldsOf.sig nd) (model T)

end FieldsOf

end ConLecheX86.F2.Prove.F11.G4T
