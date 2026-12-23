import ConLecheX86.F2.Models.Fused
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.Prove.F7.UnfoldDefM
import ConLecheX86.Prove.F7.WhnfCoreModel

open Kraken.X64

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

open ConLecheX86.Prove.F7.UnfoldDef (appFn_ok appArgs_ok args_zero)

variable {fe : EnvV} {k : KnotH} {d : Nat}

/-! ## The three none answers (as `ud_notconst`, `ud_nodefn`, `ud_lps`) -/

/-! ## The some answers: the tests passed, `v`, the arguments, the term, the tail call -/

/-! ## `fusedTermHF2`, one equation per case -/

theorem fusedTermHF2_nil (v : Handle) (σ : RState) : fusedTermHF2 v [] σ = .ok (v, σ) := rfl

theorem fusedTermHF2_nonlam {v : Handle} {w : NodeE} {args : List Handle} {σ : RState} (hne : args ≠ [])
    (hw : σ.store.viewE? v = some w) (hnl : ∀ ty b, w ≠ .lam ty b) :
    fusedTermHF2 v args σ = Red.mkAppNF2 v args σ := by
  obtain ⟨a0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  show (viewE v >>= _) σ = _
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (viewE_ok.mpr ⟨hw, rfl⟩)]
  cases w <;> first | rfl | exact absurd rfl (hnl _ _)

theorem fusedTermHF2_lam {v ty b e' : Handle} {args : List Handle} {σ σ2 : RState} (hne : args ≠ [])
    (hw : σ.store.viewE? v = some (.lam ty b)) (hp : betaPeelHF2 b 0 args.toArray 1 σ = .ok (.cont e', σ2)) :
    fusedTermHF2 v args σ = .ok (e', σ2) := by
  obtain ⟨a0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  show (viewE v >>= _) σ = _
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok (viewE_ok.mpr ⟨hw, rfl⟩)]
  show (betaPeelHF2 b 0 (a0 :: rest).toArray 1 >>= _) σ = _
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_ok hp]
  rfl

/-! ## The text's peel loop (`i` from 1, `i ≠ k` and a lambda: its body, `i + 1`), `s := 0` -/

/-- One binder more (`peel_step` at `s = 0`). -/
theorem uwp_step {t ty b : Handle} {args : List Handle} {i : Nat} {σ : RState} (hi : i < args.length)
    (hv : σ.store.viewE? t = some (.lam ty b)) :
    betaPeelHF2 t 0 args.toArray i σ = betaPeelHF2 b 0 args.toArray (i + 1) σ :=
  ConLecheX86.F2.Prove.F7.WhnfCore.peel_step (by simpa using hi) hv

/-- The loop's exit at a non-λ term with `i ≠ k`: `e' := inst_rev_range_m(t, A + 4i, i, 0)`, then
`mk_app_n(e', A, i, k)` (`peel_stop` at `s = 0`). -/
theorem uwp_stop {t e1 e2 : Handle} {tv : NodeE} {args : List Handle} {i : Nat} {σ σ1 σ2 : RState}
    (hi : i < args.length) (hv : σ.store.viewE? t = some tv) (hnl : ∀ ty b, tv ≠ .lam ty b)
    (hI : Red.instRevRangeF2 t args.toArray 0 i 0 σ = .ok (e1, σ1))
    (hM : Red.mkAppRangeF2 e1 args.toArray i args.length σ1 = .ok (e2, σ2)) :
    betaPeelHF2 t 0 args.toArray i σ = .ok (.cont e2, σ2) := by
  rw [ConLecheX86.F2.Prove.F7.WhnfCore.peel_stop (by simpa using hi) hv hnl,
    ConLecheX86.Prove.F7.WhnfCore.bind_ok hI, List.size_toArray, ConLecheX86.Prove.F7.WhnfCore.bind_ok hM]
  rfl

/-- The loop's exit at `i = k`: `e' := inst_rev_range_m(t, A + 4i, i, 0)` only (`peel_end` at `s = 0`). -/
theorem uwp_end {t e1 : Handle} {args : List Handle} {i : Nat} {σ σ1 : RState} (hi : i = args.length)
    (hI : Red.instRevRangeF2 t args.toArray 0 i 0 σ = .ok (e1, σ1)) :
    betaPeelHF2 t 0 args.toArray i σ = .ok (.cont e1, σ1) := by
  rw [ConLecheX86.F2.Prove.F7.WhnfCore.peel_end (by simpa using hi), ConLecheX86.Prove.F7.WhnfCore.bind_ok hI]
  rfl

/-! ## The three some exits -/

/-! ## The fused unfolding of `whnf`'s loop (`unfoldFusedHF2`): one equation per exit -/

theorem uf_notconst {e hd : Handle} {v : NodeE} {σ : RState} (h1 : Red.appFnS σ.store e = some hd)
    (h2 : σ.store.viewE? hd = some v) (hc : ∀ n us, v ≠ .const n us) :
    unfoldFusedHF2 fe e σ = .ok (none, σ) := by
  unfold unfoldFusedHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨v, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  cases v with
  | const n us => exact absurd rfl (hc n us)
  | _ => rm_simp [id]

theorem uf_nodefn {e hd n us : Handle} {σ : RState} (h1 : Red.appFnS σ.store e = some hd)
    (h2 : σ.store.viewE? hd = some (.const n us)) (hf : ∀ cv a b, fe.findV σ.store n ≠ some (.defnInfo cv a b)) :
    unfoldFusedHF2 fe e σ = .ok (none, σ) := by
  unfold unfoldFusedHF2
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

theorem uf_lps {e hd n us : Handle} {cv : CValH} {a : Handle} {b : ReducibilityHint} {m : Nat} {σ : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv a b)) (hl : σ.store.lsLen? us = some m) (hm : m ≠ cv.lps.length) :
    unfoldFusedHF2 fe e σ = .ok (none, σ) := by
  unfold unfoldFusedHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨_, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  rm_simp [findC, hf, lsLen, hl, hm]

theorem uf_some {e hd n us v a : Handle} {cv : CValH} {x : Handle} {b : ReducibilityHint} {args : List Handle}
    {σ σ1 σ2 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some args) (ht : fusedTermHF2 v args σ1 = .ok (a, σ2)) :
    unfoldFusedHF2 fe e σ = .ok (some a, σ2) := by
  unfold unfoldFusedHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨_, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  have hv' : constValHF2 fe hd σ = .ok (v, σ1) := hv
  have ha' := appArgs_ok (σ := σ1) ha
  rm_simp [findC, hf, lsLen, hl, hv', ha', ht]

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
