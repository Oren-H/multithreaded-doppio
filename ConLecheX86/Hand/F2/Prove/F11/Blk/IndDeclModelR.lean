import ConLecheX86.F2.Prove.F11.Blk.IndDeclModel
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-- **The marking arm's answer from the route's answer and the install fold's answer.**  `indArmHRF2 C K b nP`
runs `checkIndDelta` at the marking context `indCtxR C K` on `σ.core`, at the view `EnvV.ofT σ.env σ.wk` (an empty
overlay), then folds M4a's `installH` over the returned constants in install order (oldest first) on the state
whose core is the route's final core, and finally appends the returned projection tables to the table's
`tables`. -/
theorem indArmH_of_partsR {C : CoreI} {K : ColdI C} {b : List CInfoH} {nP : Nat}
    {σ σ₂ : DS C} {c' : C.CS} {cs : List CInfoH} {Q : List ProjTableH}
    (hd : @checkIndDeltaF2 C.CS (indCtxR C K) (EnvV.ofT σ.env σ.wk) b nP σ.core = .ok ((cs, Q), c'))
    (hinst : cs.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) ({ σ with core := c' } : DS C) = .ok σ₂) :
    indArmHRF2 C K b nP σ
      = .ok ((), { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } }) := by
  unfold indArmHRF2
  rw [hd]
  simp only []
  split
  · rename_i e hfold
    cases hinst.symm.trans hfold
  · rename_i s hfold
    have hs : σ₂ = s := by injection hinst.symm.trans hfold
    subst hs
    rfl

end ConLecheX86.F2.Prove.F11.Blk
