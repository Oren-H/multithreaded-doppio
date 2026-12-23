import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable {fe : EnvV}

theorem appFn_ok {x h : Handle} {σ : RState} (h1 : Red.appFnS σ.store x = some h) :
    Red.appFn x σ = .ok (h, σ) := by
  unfold Red.appFn Red.readS
  rm_simp [h1]

theorem appArgs_ok {x : Handle} {args : List Handle} {σ : RState} (h1 : Red.appArgsAccS σ.store x [] = some args) :
    Red.appArgs x σ = .ok (args, σ) := by
  unfold Red.appArgs Red.readS
  rm_simp [h1]

theorem mkAppN_nil (v : Handle) (σ : RState) : Red.mkAppNF2 v [] σ = .ok (v, σ) := by
  unfold Red.mkAppNF2
  rm_simp [id]

theorem ud_notconst {e hd : Handle} {v : NodeE} {σ : RState} (h1 : Red.appFnS σ.store e = some hd)
    (h2 : σ.store.viewE? hd = some v) (hc : ∀ n us, v ≠ .const n us) :
    unfoldDefinitionHF2 fe e σ = .ok (none, σ) := by
  unfold unfoldDefinitionHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨v, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  cases v with
  | const n us => exact absurd rfl (hc n us)
  | _ => rm_simp [id]

theorem ud_nodefn {e hd n us : Handle} {σ : RState} (h1 : Red.appFnS σ.store e = some hd)
    (h2 : σ.store.viewE? hd = some (.const n us)) (hf : ∀ cv a b, fe.findV σ.store n ≠ some (.defnInfo cv a b)) :
    unfoldDefinitionHF2 fe e σ = .ok (none, σ) := by
  unfold unfoldDefinitionHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨_, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  cases hc : fe.findV σ.store n with
  | none => rm_simp [findC, hc]
  | some c =>
    cases c with
    | defnInfo cv a b => exact absurd hc (hf cv a b)
    | _ => rm_simp [findC, hc]

theorem ud_lps {e hd n us : Handle} {cv : CValH} {a : Handle} {b : ReducibilityHint} {m : Nat} {σ : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv a b)) (hl : σ.store.lsLen? us = some m) (hm : m ≠ cv.lps.length) :
    unfoldDefinitionHF2 fe e σ = .ok (none, σ) := by
  unfold unfoldDefinitionHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨_, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  rm_simp [findC, hf, lsLen, hl, hm]

theorem ud_ok {e hd n us v r : Handle} {cv : CValH} {a : Handle} {b : ReducibilityHint} {args : List Handle}
    {σ σ1 σ2 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv a b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some args) (hm : Red.mkAppNF2 v args σ1 = .ok (r, σ2)) :
    unfoldDefinitionHF2 fe e σ = .ok (some r, σ2) := by
  unfold unfoldDefinitionHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨_, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  have hv' : constValHF2 fe hd σ = .ok (v, σ1) := hv
  have ha' := appArgs_ok (σ := σ1) ha
  rm_simp [findC, hf, lsLen, hl, hv', ha', hm]

/-- No arguments: the spine is its head, the argument list is empty. -/
theorem args_zero {st : Store} {e : Handle} (h : Red.numArgsS st e 0 = some 0) : Red.appArgsAccS st e [] = some [] := by
  unfold Red.numArgsS at h
  unfold Red.appArgsAccS
  cases hv : st.viewE? e with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases v with
    | app f a =>
      simp only at h
      split at h
      · rename_i hf
        have := numArgsS_ge (st := st) (h := f) (n := 1) h
        omega
      · cases h
    | _ => rfl
where
  numArgsS_ge {st : Store} : ∀ {h n m : Nat}, Red.numArgsS st h n = some m → n ≤ m := by
    intro h n m hh
    induction h using Nat.strongRecOn generalizing n with
    | _ h ih =>
      unfold Red.numArgsS at hh
      cases hv : st.viewE? h with
      | none => rw [hv] at hh; cases hh
      | some v =>
        rw [hv] at hh
        cases v with
        | app f a =>
          simp only at hh
          split at hh
          · rename_i hf
            have := ih f hf hh
            omega
          · cases hh
        | _ => simp only at hh; cases hh; exact Nat.le_refl _

end ConLecheX86.F2.Prove.F7.UnfoldDef
