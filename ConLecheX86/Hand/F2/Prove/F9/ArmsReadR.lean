import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open X86WP X86WP.Heap SepProp

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt DeclAt CVAt LpsAt)

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F9.Arms

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

section Fresh

variable [XHost]

/-- R copy of `fresh_of_ccv` (the marking resolve step).
 **`check_constant_val`'s first test, read back**: `checkConstantValAt` rejects on
`(V.findV st cv.name).isSome` before it does anything else, so an `.ok` says the name was NOT found at the view
it ran on. -/
theorem fresh_of_ccvR {C : CoreI} {K : ColdI C} {V : EnvV} {cv : CValH} {aO aR aS : Bool}
    {σ σ' : DS C} {u : Unit} (h : liftC C (checkConstantValAtR C K V cv aO aR aS) σ = .ok (u, σ')) :
    (V.findV (C.store σ.core) cv.name).isSome = false := by
  cases hf : (V.findV (C.store σ.core) cv.name).isSome with
  | false => rfl
  | true =>
    exfalso
    unfold liftC checkConstantValAtR at h
    simp only [hf, if_true] at h
    exact absurd h (by simp)

theorem installFresh_of_ccvR {A : ArmsIR} {x : AArgsR A RecK} {V : EnvV} {cv : CValH} {aO aR aS : Bool}
    {σ σ0 : DS A.C} {u : Unit}
    (hccv : liftC A.C (checkConstantValAtR A.C A.K V cv aO aR aS) σ = .ok (u, σ0))
    (hbase : V.base = σ.env) (henv : x.σ.env = σ.env)
    (hdecl : (A.C.store x.σ.core).decl = (A.C.store σ.core).decl)
    (hname : ∀ c : CInfoH, installCI x.a.r = some c → c.cv.name = cv.name) :
    InstallFreshR A x := by
  intro c hci
  have h0 : σ.env.declared (A.C.store σ.core) cv.name = false := by
    have := declared_of_findV (fresh_of_ccvR hccv)
    rwa [hbase] at this
  rw [henv, hname c hci, declared_of_decl hdecl]
  exact h0

end Fresh

end ConLecheX86.F2.Prove.F9.Arms
