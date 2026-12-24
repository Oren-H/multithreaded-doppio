import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Prove.F7.DomMatchLv.Contract

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7.DomMatchLv (domMatchLv)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App

def rawMatch (st : Store) (ks us : List Handle) (dom : Handle) (acc : Array Handle) (ta : Handle) : Bool :=
  match st.viewE? dom with
  | some (.bvar _) => !st.hasLP dom && domMatchSl st dom acc ta
  | _ => if st.hasLP dom = false ∧ st.lbr dom = 0 then domMatchSl st dom acc ta else domMatchLv st ks us acc acc.size acc.size dom 0 ta

/-- The match, the names and the levels read from the constant `hd`. -/
def rawMtH (fe : EnvV) (hd dom : Handle) (acc : Array Handle) (ta : Handle) : RM Bool := fun σ =>
  match σ.store.viewE? hd with
  | some (.const nm us) =>
    match σ.store.viewLs? us, fe.base.findH σ.store nm with
    | some usL, some c => .ok (rawMatch σ.store c.cv.lps usL dom acc ta, σ)
    | _, _ => .ok (false, σ)
  | _ => .ok (false, σ)

end ConLecheX86.F2.Prove.F7.Infer.Body.App

namespace ConLecheX86.F2.Prove.Head

noncomputable def rawF : RawFns where
  first := constTyFirst
  mark := markConstTy
  lr := ConLecheX86.F2.Prove.F7.InstLr.lrH
  mt := ConLecheX86.F2.Prove.F7.Infer.Body.App.rawMtH

/-- **`infer`'s body in the checker's knot.** -/
noncomputable abbrev inferB (L : Lim2) (fe : EnvV) : Bool → KnotH → Nat → Handle → RM Handle := fun eager k d e => inferBodyRHF2 L rawF eager k fe d e

end ConLecheX86.F2.Prove.Head
