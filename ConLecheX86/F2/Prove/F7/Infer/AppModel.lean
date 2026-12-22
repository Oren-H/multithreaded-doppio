import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.M3b.Spine
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-! ## The spine readers -/

/-! ## The body's app clause -/

section

variable (k : KnotH) (fe : EnvV) (d : Nat)

/-- The full grade's app clause, from the head's type: the spine walk with the domain match. -/
theorem body_app {e : Handle} {f a hd : Handle} {args : List Handle} {σ σ₁ : RState} {tf : Handle}
    (hv : σ.store.viewE? e = some (.app f a)) (hh : Red.appFnS σ.store e = some hd)
    (ha : Red.appArgsAccS σ.store e [] = some args) (hinf : k.infer d hd σ = .ok (tf, σ₁)) :
    inferBodySHF2 k fe d e σ = inferSpineDHF2 k fe d tf #[] args σ₁ := by
  delta inferBodySHF2
  rw [RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  delta getAppFnH getAppArgsH Red.appFn Red.appArgs
  rw [RM.bind_ok (Red.readS_ok.2 ⟨hh, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨ha, rfl⟩), RM.bind_ok hinf]

/-- The io grade's app clause, from the head's io type. -/
theorem bodyIO_app {e : Handle} {f a hd : Handle} {args : List Handle} {σ σ₁ : RState} {tf : Handle}
    (hv : σ.store.viewE? e = some (.app f a)) (hh : Red.appFnS σ.store e = some hd)
    (ha : Red.appArgsAccS σ.store e [] = some args) (hinf : k.inferIO d hd σ = .ok (tf, σ₁)) :
    inferBodyIOHF2 k fe d e σ = inferSpineIOHF2 k d tf #[] args σ₁ := by
  delta inferBodyIOHF2
  rw [RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  delta getAppFnH getAppArgsH Red.appFn Red.appArgs
  rw [RM.bind_ok (Red.readS_ok.2 ⟨hh, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨ha, rfl⟩), RM.bind_ok hinf]

/-! ## The spine walks, one step -/

theorem spineIO_nil (ty : Handle) (acc : Array Handle) (σ : RState) :
    inferSpineIOHF2 k d ty acc [] σ = instListRevHF2 ty acc 0 σ := by
  rw [inferSpineIOHF2.eq_1]

theorem spineIO_pi {ty dom body a : Handle} {acc : Array Handle} {rest : List Handle} {σ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) :
    inferSpineIOHF2 k d ty acc (a :: rest) σ = inferSpineIOHF2 k d body (acc.push a) rest σ := by
  rw [inferSpineIOHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]

theorem spineIO_npi {ty a ty' w dom body : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : instListRevHF2 ty acc 0 σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) :
    inferSpineIOHF2 k d ty acc (a :: rest) σ = inferSpineIOHF2 k d body #[a] rest σ₂ := by
  rw [inferSpineIOHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]

end

/-! ## The spine walk with the domain match, one step -/

section

variable (k : KnotH) (fe : EnvV) (d : Nat)

/-- The match reads the state: its run returns `domMatchSl` of the store and the state unchanged. -/
theorem domMatchH_ok (e : Handle) (vs : Array Handle) (t : Handle) (σ : RState) :
    domMatchH e vs t σ = .ok (domMatchSl σ.store e vs t, σ) := rfl

theorem spineD_nil (ty : Handle) (acc : Array Handle) (σ : RState) :
    inferSpineDHF2 k fe d ty acc [] σ = instListRevHF2 ty acc 0 σ := by
  rw [inferSpineDHF2.eq_1]

/-- A `∀` type whose domain MATCHES the argument's type: the next argument, nothing else run. -/
theorem spineD_pi_hit {ty dom body a ta : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hm : domMatchSl σ₁.store dom acc ta = true) :
    inferSpineDHF2 k fe d ty acc (a :: rest) σ = inferSpineDHF2 k fe d body (acc.push a) rest σ₁ := by
  rw [inferSpineDHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  rw [RM.bind_ok h1, RM.bind_ok (domMatchH_ok dom acc ta σ₁), hm]
  rfl

theorem spineD_pi_miss {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hm : domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH k fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineDHF2 k fe d ty acc (a :: rest) σ = inferSpineDHF2 k fe d body (acc.push a) rest σ₃ := by
  rw [inferSpineDHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  rw [RM.bind_ok h1, RM.bind_ok (domMatchH_ok dom acc ta σ₁), hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h2, RM.bind_ok h3]
  rfl

theorem spineD_npi {ty a ty' w dom body ta : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : instListRevHF2 ty acc 0 σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) (h3 : k.infer d a σ₂ = .ok (ta, σ₃))
    (h4 : defeqArgH k fe d a ta dom σ₃ = .ok (true, σ₄)) :
    inferSpineDHF2 k fe d ty acc (a :: rest) σ = inferSpineDHF2 k fe d body #[a] rest σ₄ := by
  rw [inferSpineDHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
    simp only
    rw [RM.bind_ok h3, RM.bind_ok h4]
    rfl

end

/-- The arguments pushed since the last head normal form (`s`), up to `i`. -/
def accOf (args : List Handle) (s i : Nat) : List Handle := (args.drop s).take (i - s)

theorem accOf_self (args : List Handle) (s : Nat) : accOf args s s = [] := by simp [accOf]

theorem accOf_succ {args : List Handle} {s i : Nat} (hs : s ≤ i) (hi : i < args.length) :
    accOf args s (i + 1) = accOf args s i ++ [args[i]] := by
  unfold accOf
  rw [show i + 1 - s = (i - s) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show s + (i - s) = i by omega, List.getElem?_eq_getElem hi]
  rfl

theorem accOf_push {args : List Handle} {s i : Nat} (hs : s ≤ i) (hi : i < args.length) :
    (accOf args s i).toArray.push args[i] = (accOf args s (i + 1)).toArray := by
  rw [accOf_succ hs hi]; simp

theorem accOf_one {args : List Handle} {i : Nat} (hi : i < args.length) :
    (accOf args i (i + 1)).toArray = #[args[i]] := by
  rw [accOf_succ (Nat.le_refl i) hi, accOf_self]; rfl

theorem accOf_length {args : List Handle} {s i : Nat} (hs : s ≤ i) (hi : i ≤ args.length) :
    (accOf args s i).length = i - s := by
  simp [accOf]; omega

theorem drop_cons {args : List Handle} {i : Nat} (hi : i < args.length) :
    args.drop i = args[i] :: args.drop (i + 1) := List.drop_eq_getElem_cons hi

theorem getD_eq {args : List Handle} {i : Nat} (hi : i < args.length) : args.getD i 0 = args[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem accOf_pushD {args : List Handle} {s i : Nat} (hs : s ≤ i) (hi : i < args.length) :
    (accOf args s i).toArray.push (args.getD i 0) = (accOf args s (i + 1)).toArray := by
  rw [getD_eq hi]; exact accOf_push hs hi

theorem accOf_oneD {args : List Handle} {i : Nat} (hi : i < args.length) :
    (accOf args i (i + 1)).toArray = #[args.getD i 0] := by
  rw [getD_eq hi]; exact accOf_one hi

theorem drop_consD {args : List Handle} {i : Nat} (hi : i < args.length) :
    args.drop i = args.getD i 0 :: args.drop (i + 1) := by
  rw [getD_eq hi]; exact drop_cons hi

theorem accOf_mem {args : List Handle} {s i : Nat} {a : Handle} (h : a ∈ accOf args s i) : a ∈ args :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem getD_mem {args : List Handle} {i : Nat} (hi : i < args.length) : args.getD i 0 ∈ args := by
  rw [getD_eq hi]; exact List.getElem_mem hi

end ConLecheX86.F2.Prove.F7.Infer.Body.App
