import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F7.Slc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Slc

open ConLecheX86.Model

/-- One character: `lit c`, `Char.ofNat (lit c)`, `consCh (..)`, applied to the list `e`. -/
def stepS (ofNat consCh : Handle) (c : Char) (e : Handle) (st : Store) : Option (Handle × Store) :=
  match st.mkNatLitC2 c.toNat with
  | none => none
  | some (l, st) =>
    match st.mkApp2 ofNat l with
    | none => none
    | some (x, st) =>
      match st.mkApp2 consCh x with
      | none => none
      | some (a, st) => st.mkApp2 a e

/-- The list of the characters `cs`, built from the back onto `e`. -/
def foldS (ofNat consCh : Handle) : List Char → Handle → Store → Option (Handle × Store)
  | [], e, st => some (e, st)
  | c :: cs, e, st =>
    match foldS ofNat consCh cs e st with
    | none => none
    | some (e', st') => stepS ofNat consCh c e' st'

/-- The whole run: the list of the characters of `x` onto `nilE`, then `ofList` applied to it. -/
def strLitS (ofNat consCh nilE ofList : Handle) (x : String) (st : Store) : Option (Handle × Store) :=
  match foldS ofNat consCh x.toList nilE st with
  | none => none
  | some (e, st') => st'.mkApp2 ofList e

theorem foldS_cons (ofNat consCh : Handle) (c : Char) (cs : List Char) (e : Handle) (st : Store) :
    foldS ofNat consCh (c :: cs) e st =
      match foldS ofNat consCh cs e st with
      | none => none
      | some (e', st') => stepS ofNat consCh c e' st' := rfl

end ConLecheX86.F2.Prove.F7.Slc
