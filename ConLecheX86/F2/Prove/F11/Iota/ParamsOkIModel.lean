import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M4b.Route
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open ConLecheX86.F2.Prove.F11 (TierI)

variable (T : TierI)

theorem view_ok {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    (@view RState (T.I) h) σ = .ok (v, σ) := by
  show (match (T.I.store σ).viewE? h with
    | some v => pure v
    | none => fail (CheckError.internal "arena: dangling expression handle") : AM RState NodeE) σ = _
  rw [T.store_eq, hv]; rfl

theorem pstl_pi {F : Nat} {h t b : Handle} {σ : RState} {r : Option Nat}
    (hv : σ.store.viewE? h = some (.forallE t b)) (hr : (@piSortTeleLen? RState T.I F b) σ = .ok (r, σ)) :
    (@piSortTeleLen? RState T.I (F + 1) h) σ = .ok (r.map (· + 1), σ) := by
  rw [@piSortTeleLen?.eq_2 RState T.I, ConLecheX86.Prove.F7.RM.bind_ok (view_ok T hv)]
  show (do let r ← @piSortTeleLen? RState T.I F b; pure (r.map (· + 1)) : RM _) σ = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok hr]; rfl

theorem pstl_sort {F : Nat} {h u : Handle} {σ : RState} (hv : σ.store.viewE? h = some (.sort u)) :
    (@piSortTeleLen? RState T.I (F + 1) h) σ = .ok (some 0, σ) := by
  rw [@piSortTeleLen?.eq_2 RState T.I, ConLecheX86.Prove.F7.RM.bind_ok (view_ok T hv)]; rfl

theorem pstl_other {F : Nat} {h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? h = some v)
    (h7 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 7) (h3 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 3) :
    (@piSortTeleLen? RState T.I (F + 1) h) σ = .ok (none, σ) := by
  rw [@piSortTeleLen?.eq_2 RState T.I, ConLecheX86.Prove.F7.RM.bind_ok (view_ok T hv)]
  cases v <;> first | rfl | exact absurd rfl h7 | exact absurd rfl h3

theorem ipo_ind_go {nP : Nat} {cv : CValH} {caps : IndCapsH} {rest : List CInfoH} {σ : RState} {r : Option Nat}
    (hr : (@piSortTeleLen? RState T.I coreWalkFuel cv.type) σ = .ok (r, σ))
    (hok : (match r with | some n => decide (nP ≤ n) | none => true) = true) :
    (@indParamsOk RState T.I nP (.indInfo cv caps :: rest)) σ = (@indParamsOk RState T.I nP rest) σ := by
  rw [@indParamsOk.eq_2 RState T.I]
  rw [ConLecheX86.Prove.F7.RM.bind_ok hr]
  rcases r with _ | n
  · rfl
  · show (if decide (nP ≤ n) = true then @indParamsOk RState T.I nP rest else pure false : RM _) σ = _
    simp only at hok; rw [hok]; rfl

theorem ipo_ind_no {nP : Nat} {cv : CValH} {caps : IndCapsH} {rest : List CInfoH} {σ : RState} {n : Nat}
    (hr : (@piSortTeleLen? RState T.I coreWalkFuel cv.type) σ = .ok (some n, σ)) (hlt : n < nP) :
    (@indParamsOk RState T.I nP (.indInfo cv caps :: rest)) σ = .ok (false, σ) := by
  rw [@indParamsOk.eq_2 RState T.I]
  rw [ConLecheX86.Prove.F7.RM.bind_ok hr]
  have : decide (nP ≤ n) = false := decide_eq_false (by omega)
  show (if decide (nP ≤ n) = true then @indParamsOk RState T.I nP rest else pure false : RM _) σ = _
  rw [this]; rfl

theorem ipo_ctor_go {nP : Nat} {cv : CValH} {nPc nF : Nat} {Ty : Handle} {rest : List CInfoH} {σ : RState}
    (he : nPc = nP) :
    (@indParamsOk RState T.I nP (.ctorInfo cv nPc nF Ty :: rest)) σ = (@indParamsOk RState T.I nP rest) σ := by
  rw [@indParamsOk.eq_3 RState T.I]
  subst he
  show (if (nPc == nPc) = true then @indParamsOk RState T.I nPc rest else pure false : RM _) σ = _
  rw [beq_self_eq_true]; rfl

theorem ipo_ctor_no {nP : Nat} {cv : CValH} {nPc nF : Nat} {Ty : Handle} {rest : List CInfoH} {σ : RState}
    (he : nPc ≠ nP) :
    (@indParamsOk RState T.I nP (.ctorInfo cv nPc nF Ty :: rest)) σ = .ok (false, σ) := by
  rw [@indParamsOk.eq_3 RState T.I]
  show (if (nPc == nP) = true then @indParamsOk RState T.I nP rest else pure false : RM _) σ = _
  rw [show (nPc == nP) = false from beq_false_of_ne he]; rfl

theorem ipo_recs {nP : Nat} {σ : RState} :
    ∀ l : List CInfoH, (∀ c ∈ l, ConLecheX86.Prove.F1.Decl.ciKind c = 3) → (@indParamsOk RState T.I nP l) σ = .ok (true, σ)
  | [], _ => by rw [@indParamsOk.eq_1 RState T.I]; rfl
  | c :: l, h => by
    have h3 := h c (List.mem_cons_self ..)
    have ih := ipo_recs (nP := nP) (σ := σ) l (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    cases c <;> (try simp [ConLecheX86.Prove.F1.Decl.ciKind] at h3)
    rw [@indParamsOk.eq_def RState T.I]
    exact ih

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
