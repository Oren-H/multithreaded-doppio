import ConLecheX86.F2.Models.Fused
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.Prove.F7.UnfoldDefM
import ConLecheX86.Prove.F7.WhnfCoreModel

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

open ConLecheX86.Prove.F7.UnfoldDef (appFn_ok appArgs_ok args_zero)

variable {fe : EnvV} {k : KnotH} {d : Nat}

/-! ## The three none answers (as `ud_notconst`, `ud_nodefn`, `ud_lps`) -/

theorem uwc_nodefn {e hd n us : Handle} {σ : RState} (h1 : Red.appFnS σ.store e = some hd)
    (h2 : σ.store.viewE? hd = some (.const n us)) (hf : ∀ cv a b, fe.findV σ.store n ≠ some (.defnInfo cv a b)) :
    unfoldWhnfCHF2 k fe d e σ = .ok (none, σ) := by
  unfold unfoldWhnfCHF2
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

/-! ## The some answers: the tests passed, `v`, the arguments, the term, the tail call -/

/-- The common path of the three some answers: the term `fusedTermHF2 v args`, then the cheap weak-head step. -/
theorem uwc_some {e hd n us v a r : Handle} {cv : CValH} {x : Handle} {b : ReducibilityHint} {args : List Handle}
    {σ σ1 σ2 σ3 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some args) (ht : fusedTermHF2 v args σ1 = .ok (a, σ2))
    (hr : k.whnfCore true d a σ2 = .ok (r, σ3)) :
    unfoldWhnfCHF2 k fe d e σ = .ok (some r, σ3) := by
  unfold unfoldWhnfCHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨hd, σ, appFn_ok h1, ?_⟩
  rw [ConLecheX86.Link.RM.bind_ok]
  refine ⟨_, σ, viewE_ok.mpr ⟨h2, rfl⟩, ?_⟩
  have hv' : constValHF2 fe hd σ = .ok (v, σ1) := hv
  have ha' := appArgs_ok (σ := σ1) ha
  rm_simp [findC, hf, lsLen, hl, hv', ha', ht, hr]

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

theorem uwp_take {t e1 : Handle} {args : List Handle} {i : Nat} {σ σ1 : RState} (hi : i ≤ args.length)
    (h : Red.instRevRangeF2 t (args.take i).toArray 0 i 0 σ = .ok (e1, σ1)) :
    Red.instRevRangeF2 t args.toArray 0 i 0 σ = .ok (e1, σ1) := by
  rw [← ConLecheX86.F2.Prove.F7.WhnfCore.instRevRange_take hi]
  exact h

/-! ## The three some exits -/

/-- No arguments (`k = 0`): the tail jump `whnf_core(v, 1, d)`. -/
theorem uwc_k0 {e hd n us v r : Handle} {cv : CValH} {x : Handle} {b : ReducibilityHint} {σ σ1 σ2 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some []) (hr : k.whnfCore true d v σ1 = .ok (r, σ2)) :
    unfoldWhnfCHF2 k fe d e σ = .ok (some r, σ2) :=
  uwc_some h1 h2 hf hl hv ha (fusedTermHF2_nil v σ1) hr

/-- `uwc_k0` with the count the text reads (`spine_len`'s `k = 0`, through `args_zero`). -/
theorem uwc_k0n {e hd n us v r : Handle} {cv : CValH} {x : Handle} {b : ReducibilityHint} {σ σ1 σ2 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (hn : Red.numArgsS σ1.store e 0 = some 0) (hr : k.whnfCore true d v σ1 = .ok (r, σ2)) :
    unfoldWhnfCHF2 k fe d e σ = .ok (some r, σ2) :=
  uwc_k0 h1 h2 hf hl hv (args_zero hn) hr

/-- Arguments, `v` not a lambda: `a₂ := mk_app_n(v, A, 0, k)`, the tail jump `whnf_core(a₂, 1, d)`. -/
theorem uwc_nonlam {e hd n us v a2 r : Handle} {cv : CValH} {x : Handle} {b : ReducibilityHint}
    {args : List Handle} {w : NodeE} {σ σ1 σ2 σ3 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some args) (hne : args ≠ [])
    (hw : σ1.store.viewE? v = some w) (hnl : ∀ ty b, w ≠ .lam ty b)
    (hm : Red.mkAppNF2 v args σ1 = .ok (a2, σ2)) (hr : k.whnfCore true d a2 σ2 = .ok (r, σ3)) :
    unfoldWhnfCHF2 k fe d e σ = .ok (some r, σ3) :=
  uwc_some h1 h2 hf hl hv ha ((fusedTermHF2_nonlam hne hw hnl).trans hm) hr

/-- Arguments, `v` a lambda with body `bd`: the peel of `bd` against the arguments from 1 (its answer `e'`:
`uwp_step`, `uwp_stop`, `uwp_end`), the tail jump `whnf_core(e', 1, d)`. -/
theorem uwc_lam {e hd n us v ty bd e' r : Handle} {cv : CValH} {x : Handle} {b : ReducibilityHint}
    {args : List Handle} {σ σ1 σ2 σ3 : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some args) (hne : args ≠ [])
    (hw : σ1.store.viewE? v = some (.lam ty bd))
    (hp : betaPeelHF2 bd 0 args.toArray 1 σ1 = .ok (.cont e', σ2)) (hr : k.whnfCore true d e' σ2 = .ok (r, σ3)) :
    unfoldWhnfCHF2 k fe d e σ = .ok (some r, σ3) :=
  uwc_some h1 h2 hf hl hv ha (fusedTermHF2_lam hne hw hp) hr

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
