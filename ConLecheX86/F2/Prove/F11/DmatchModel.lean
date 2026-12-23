import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M3b.ProjGuardLink
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DmatchModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dmatch
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch

section Model

variable (T : TierI)

theorem targetHoles_append (I : IndCtx RState) :
    ∀ (xs ys : List Handle) (base : Nat),
      @targetHolesF2 RState I (xs ++ ys) base = (do
        let a ← @targetHolesF2 RState I xs base
        let b ← @targetHolesF2 RState I ys (base + xs.length)
        pure (a ++ b))
  | [], ys, base => by simp [targetHolesF2]
  | x :: xs, ys, base => by
    simp only [List.cons_append, targetHolesF2, targetHoles_append I xs ys (base + 1), bind_assoc, pure_bind,
      List.length_cons, List.cons_append]
    congr 1; funext v; congr 1; funext a; congr 1; funext b
    rw [show base + 1 + xs.length = base + (xs.length + 1) by omega]

/-- **One more hole**: the holes of the first `t + 1` formers are the first `t`'s and the intern of
`fvar (base + t) xs[t]`. -/
theorem targetHoles_take_succ (I : IndCtx RState) (xs : List Handle) (base t : Nat) (ht : t < xs.length) :
    @targetHolesF2 RState I (xs.take (t + 1)) base = (do
      let a ← @targetHolesF2 RState I (xs.take t) base
      let v ← @internFVarEF2 RState I (base + t) xs[t]
      pure (a ++ [v])) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, targetHoles_append,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
  simp only [targetHolesF2, bind_assoc, pure_bind]

/-- At a `TierI` the hole's intern is the maker's model `mkFVarH` (`st_mk_fvar`'s). -/
theorem internFVarE_eq (i ty : Handle) : @internFVarEF2 RState T.I i ty = ConLecheX86.Model.M3c.mkFVarHF2 i ty := by
  unfold internFVarEF2
  rw [tier_internE]
  rfl

/-- **The class match when the levels are equivalent**: the model's value is the parameter defeq's on the holes. -/
theorem tcm_true {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape} {fts pfvs ds eds : List Handle}
    {us lvls lv : Handle} {hs : List Handle} {σ σ1 σh : RState}
    (hl : @lvlsEq? RState T.I us lvls σ = .ok (some true, σ1))
    (hp : @paramLevelsF2 RState T.I p.lps σ1 = .ok (lv, σ1))
    (hh : @targetHolesF2 RState T.I fts pfvs.length σ1 = .ok (hs, σh)) :
    @targetClassMatchF2 RState T.I mode fe p fts pfvs us ds lvls eds σ =
      @targetParamsDefEqF2 RState T.I mode fe (pfvs.length + fts.length) p.memberNames lv hs pfvs ds eds σh := by
  unfold targetClassMatchF2
  rw [RM.bind_ok hl]
  show (do let blvls ← @paramLevelsF2 RState T.I p.lps
           let holes ← @targetHolesF2 RState T.I fts pfvs.length
           @targetParamsDefEqF2 RState T.I mode fe (pfvs.length + fts.length) p.memberNames blvls holes pfvs ds eds) σ1 = _
  rw [RM.bind_ok hp, RM.bind_ok hh]

/-- **The class match when the levels are not equivalent** (false or exhausted, D9): `false`, at the state the
comparison left. -/
theorem tcm_false {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape} {fts pfvs ds eds : List Handle}
    {us lvls : Handle} {r : Option Bool} {σ σ1 : RState}
    (hl : @lvlsEq? RState T.I us lvls σ = .ok (r, σ1)) (hr : r ≠ some true) :
    @targetClassMatchF2 RState T.I mode fe p fts pfvs us ds lvls eds σ = .ok (false, σ1) := by
  unfold targetClassMatchF2
  rw [RM.bind_ok hl]
  match r, hr with
  | some false, _ => rfl
  | none, _ => rfl

/-- **The holes after one more former**, as a run: the first `t`'s holes, then the intern of `fvar (base + t) xs[t]`. -/
theorem holes_step (I : IndCtx RState) {xs : List Handle} {base t : Nat} (ht : t < xs.length) {hs : List Handle}
    {σ0 σ σ' : RState} {v : Handle}
    (h1 : @targetHolesF2 RState I (xs.take t) base σ0 = .ok (hs, σ))
    (h2 : @internFVarEF2 RState I (base + t) xs[t] σ = .ok (v, σ')) :
    @targetHolesF2 RState I (xs.take (t + 1)) base σ0 = .ok (hs ++ [v], σ') := by
  rw [targetHoles_take_succ I xs base t ht, RM.bind_ok h1, RM.bind_ok h2]
  rfl

end Model

end ConLecheX86.F2.Prove.F11.Dmatch
