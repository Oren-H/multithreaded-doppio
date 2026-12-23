import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.M4b.GenRec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3
open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Records made by `ib_classes_nfs` -/

/-! ## `ib_classes_nfs` -/

namespace ClassesNfs

open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassesNfs
variable [XHost]

/-- The model: M4b's `classesNfs` at `T.I`. -/
noncomputable def model (T : TierI) (a : ConLecheX86.Prove.F11.G4.P3.ClassesNfs.Args) (fe : EnvV) : RM (List TargetMajor) :=
  @classesNfsF2 RState T.I a.mode fe a.p a.fts a.es a.ms

noncomputable def nfsC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P3.ClassesNfs.Args) := ibC T (ConLecheX86.Prove.F11.G4.P3.ClassesNfs.sig nd) (model T)

end ClassesNfs

end ConLecheX86.F2.Prove.F11.G4.P3
