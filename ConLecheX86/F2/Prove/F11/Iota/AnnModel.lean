import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open Lean Elab Tactic in
/-- `ann_has_u64At`: succeeds when the main goal's target names `u64At` (a 64-bit word of the arena read into the
machine state, e.g. by `cmpq $1, 8(%r15,%rcx,4)`), fails otherwise; the `ib_ann_eq` proofs step to that read and
make it opaque before the walk goes on. -/
elab "ann_has_u64At" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun e => match e with | .const (.str _ "u64At") _ => true | _ => false).isSome do
    throwError "ann_has_u64At: no u64At in the goal"

/-- The name the code compares: a unit read zero-extended, cut to 32 bits and extended again, is the unit. -/
theorem ri32 {u : BitVec 32} {nm : Nat} (h : (BitVec.setWidth 64 u).toNat = nm) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 u))).toNat = nm := by
  have := u.isLt
  simp only [BitVec.toNat_setWidth] at h ⊢
  omega

theorem slot_eq2 {u : BitVec 32} {nm : Nat} {hs : List (BitVec 32)} {j : Nat}
    (hri : (BitVec.setWidth 64 u).toNat = nm) (hq : u = hs.getD j 0#32) : nm = (hs.getD j 0#32).toNat := by
  have := u.isLt
  rw [← hri, ← hq, BitVec.toNat_setWidth]; omega

theorem slot_ne2 {u : BitVec 32} {nm : Nat} {hs : List (BitVec 32)} {j : Nat}
    (hri : (BitVec.setWidth 64 u).toNat = nm) (hq : (u == hs.getD j 0#32) = false) :
    nm ≠ (hs.getD j 0#32).toNat := by
  have := u.isLt
  simp only [beq_eq_false_iff_ne, ne_eq] at hq
  intro h; apply hq; apply BitVec.eq_of_toNat_eq
  rw [← h, ← hri, BitVec.toNat_setWidth]; omega

variable [I : IndCtx RState] (hI : ILaw I)
include hI

theorem viewLsLen_run {σ : RState} {us : Handle} {l : List Handle} (hu : σ.store.viewLs? us = some l) :
    (viewLsLen us : AM RState (Option Nat)) σ = .ok (some l.length, σ) := by
  delta viewLsLen
  rm_simp [getStore_run, hI.store, Store.lsLen?, hu]

theorem annEq_yes (fe : EnvV) {F s c : Nat} {σ σ1 : RState}
    (h : (lvlEq coreWalkFuel s c : AM RState Bool) σ = .ok (true, σ1)) :
    (annEqF2 fe (F + 1) s c : AM RState Bool) σ = .ok (true, σ1) := by
  rw [ConLecheX86.Model.Ind.annEqF2]; rm_simp [h]

theorem annEq_notapp (fe : EnvV) {F s c : Nat} {σ σ1 : RState} {vc : NodeE}
    (h : (lvlEq coreWalkFuel s c : AM RState Bool) σ = .ok (false, σ1)) (hc : σ1.store.viewE? c = some vc)
    (hn : etag vc ≠ .app) :
    (annEqF2 fe (F + 1) s c : AM RState Bool) σ = .ok (false, σ1) := by
  have htc := tagOf_run hI hc
  rw [ConLecheX86.Model.Ind.annEqF2]; rm_simp [h, htc, hn]

theorem annEq_two (fe : EnvV) {F s c f x g a n us o t : Nat} {σ σ1 : RState} {l : List Handle}
    (h : (lvlEq coreWalkFuel s c : AM RState Bool) σ = .ok (false, σ1))
    (hc : σ1.store.viewE? c = some (.app f x)) (hf : σ1.store.viewE? f = some (.app g a))
    (hg : σ1.store.viewE? g = some (.const n us)) (hu : σ1.store.viewLs? us = some l)
    (ho : (topNameF2 "optParam" : AM RState Handle) σ1 = .ok (o, σ1))
    (ht : (topNameF2 "autoParam" : AM RState Handle) σ1 = .ok (t, σ1)) :
    (annEqF2 fe (F + 1) s c : AM RState Bool) σ =
      if l.length = 1 ∧ (n == o || n == t) = true then
        ((do if ← annIdentF2 fe n 2 then annEqF2 fe F s a else pure false) : AM RState Bool) σ1
      else .ok (false, σ1) := by
  have htc := tagOf_run hI hc
  have htf := tagOf_run hI hf
  have htg := tagOf_run hI hg
  have hl := viewLsLen_run hI hu
  rw [ConLecheX86.Model.Ind.annEqF2]
  rm_simp [h, htc, htf, htg, etag, viewApp_def, viewConst_def, getStore_run, hI.store, hc, hf, hg, hl]
  by_cases e : l.length = 1
  · rw [e]; rm_simp [ho, ht]
    split <;> rfl
  · simp only [e, false_and, ite_false]
    rfl

theorem annEq_one (fe : EnvV) {F s c f x n us o t : Nat} {σ σ1 : RState} {l : List Handle}
    (h : (lvlEq coreWalkFuel s c : AM RState Bool) σ = .ok (false, σ1))
    (hc : σ1.store.viewE? c = some (.app f x)) (hf : σ1.store.viewE? f = some (.const n us))
    (hu : σ1.store.viewLs? us = some l)
    (ho : (topNameF2 "outParam" : AM RState Handle) σ1 = .ok (o, σ1))
    (ht : (topNameF2 "semiOutParam" : AM RState Handle) σ1 = .ok (t, σ1)) :
    (annEqF2 fe (F + 1) s c : AM RState Bool) σ =
      if l.length = 1 ∧ (n == o || n == t) = true then
        ((do if ← annIdentF2 fe n 1 then annEqF2 fe F s x else pure false) : AM RState Bool) σ1
      else .ok (false, σ1) := by
  have htc := tagOf_run hI hc
  have htf := tagOf_run hI hf
  have hl := viewLsLen_run hI hu
  rw [ConLecheX86.Model.Ind.annEqF2]
  rm_simp [h, htc, htf, etag, viewApp_def, viewConst_def, getStore_run, hI.store, hc, hf, hl]
  by_cases e : l.length = 1
  · rw [e]; rm_simp [ho, ht]
    split <;> rfl
  · simp only [e, false_and, ite_false]
    rfl

theorem annEq_two_notconst (fe : EnvV) {F s c f x g a : Nat} {σ σ1 : RState} {vg : NodeE}
    (h : (lvlEq coreWalkFuel s c : AM RState Bool) σ = .ok (false, σ1))
    (hc : σ1.store.viewE? c = some (.app f x)) (hf : σ1.store.viewE? f = some (.app g a))
    (hg : σ1.store.viewE? g = some vg) (hn : etag vg ≠ .const) :
    (annEqF2 fe (F + 1) s c : AM RState Bool) σ = .ok (false, σ1) := by
  have htc : (tagOf c : AM RState ETag) σ1 = .ok (.app, σ1) := tagOf_run hI hc
  have htf : (tagOf f : AM RState ETag) σ1 = .ok (.app, σ1) := tagOf_run hI hf
  have htg := tagOf_run hI hg
  have hn' : (etag vg == ETag.const) = false := by simp [hn]
  rw [ConLecheX86.Model.Ind.annEqF2]
  rm_simp [h, htc, htf, htg, viewApp_def, getStore_run, hI.store, hc, hf, hn']

theorem annEq_other (fe : EnvV) {F s c f x : Nat} {σ σ1 : RState} {vf : NodeE}
    (h : (lvlEq coreWalkFuel s c : AM RState Bool) σ = .ok (false, σ1))
    (hc : σ1.store.viewE? c = some (.app f x)) (hf : σ1.store.viewE? f = some vf) (h1 : etag vf ≠ .app)
    (h2 : etag vf ≠ .const) :
    (annEqF2 fe (F + 1) s c : AM RState Bool) σ = .ok (false, σ1) := by
  have htc : (tagOf c : AM RState ETag) σ1 = .ok (.app, σ1) := tagOf_run hI hc
  have htf := tagOf_run hI hf
  have h1' : (etag vf == ETag.app) = false := by simp [h1]
  have h2' : (etag vf == ETag.const) = false := by simp [h2]
  rw [ConLecheX86.Model.Ind.annEqF2]
  rm_simp [h, htc, htf, viewApp_def, getStore_run, hI.store, hc, h1', h2']

end ConLecheX86.F2.Prove.F11.Iota
