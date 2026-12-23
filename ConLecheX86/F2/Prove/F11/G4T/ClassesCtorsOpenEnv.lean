import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.G4T.ASpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.F2.Prove.F11

def fieldsOfEC [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.G4T.FieldsOf.Args) :=
  ConLecheX86.F2.Prove.F11.ibEC T (ConLecheX86.Prove.F11.G4T.FieldsOf.sig nd)
    (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.F2.Prove.F11

def fieldsAgreeEC [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.G4T.FieldsAgree.Cx) :=
  ConLecheX86.F2.Prove.F11.ibEC T (ConLecheX86.Prove.F11.G4T.FieldsAgree.faSig nd)
    (fun x fe => @classFieldsAgreeF2 RState T.I x.mode fe x.p x.formerTys x.ms x.fvs x.es 0 x.kinds)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
