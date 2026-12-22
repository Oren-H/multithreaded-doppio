import Lean

namespace ConLecheX86.Hand.PinTie.KRfl

open Lean Elab Command

elab "#kernel_rfl " n:ident lhs:term:max rhs:term:max : command => do
  let (ty, val) ← liftTermElabM do
    let l ← Term.elabTerm lhs none
    let r ← Term.elabTerm rhs (← Meta.inferType l)
    Term.synthesizeSyntheticMVarsNoPostponing
    let l ← instantiateMVars l
    let r ← instantiateMVars r
    let α ← Meta.inferType l
    let u ← Meta.getLevel α
    return (mkApp3 (mkConst ``Eq [u]) α l r, mkApp2 (mkConst ``Eq.refl [u]) α l)
  let name := (← getCurrNamespace) ++ n.getId
  let t0 ← IO.monoMsNow
  liftCoreM <| addDecl (.thmDecl { name := name, levelParams := [], type := ty, value := val })
  let t1 ← IO.monoMsNow
  logInfo m!"{name}: added in {t1 - t0} ms"

end ConLecheX86.Hand.PinTie.KRfl
