import ConLecheX86.F2.Prove.F11.Iota.Model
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F11.Iota.AnnIdentM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11.Iota

variable [I : IndCtx RState] (hI : ILaw I)

theorem viewL_def (h : Handle) : (viewL h : AM RState NodeL) =
    (do match (← getStore).viewL? h with
      | some v => pure v | none => fail (.internal "arena: dangling level handle")) := rfl

theorem viewBVar_def (h : Handle) : (viewBVar h : AM RState (Option Nat)) =
    (do match (← getStore).viewE? h with | some (.bvar i) => pure (some i) | _ => pure none) := rfl

theorem viewLsLen_def (h : Handle) : (viewLsLen h : AM RState (Option Nat)) =
    (do return (← getStore).lsLen? h) := rfl

theorem find_def (fe : EnvV) (n : Handle) : (fe.find? n : AM RState (Option CInfoH)) =
    (do return EnvV.findV (← getStore) fe n) := rfl

theorem intern_def (v : Node) : (internF2 v : AM RState Handle) =
    (do match (← getStore).intern2 v with
      | some (h, st') => setStore st'; pure h
      | none => fail (.native "arena: store full")) := rfl

/-- The pad-first intern of H2's chunk-maker sites (`internMkF2`, the image of the alias `Ind.internMk`). -/
theorem internMk_def (v : Node) : (internMkF2 v : AM RState Handle) =
    (do match (← getStore).internC2 v with
      | some (h, st') => setStore st'; pure h
      | none => fail (.native "arena: store full")) := rfl

section Runs

include hI

theorem find_run (fe : EnvV) (σ : RState) (n : Handle) :
    (fe.find? n : AM RState (Option CInfoH)) σ = .ok (fe.findV σ.store n, σ) := by
  rw [find_def]; rm_simp [getStore_run, hI.store]

/-! ## `annIdentF2` -/

theorem ai_nodef (fe : EnvV) {n ar : Nat} {σ : RState}
    (h : ∀ cv v hh, fe.findV σ.store n ≠ some (.defnInfo cv v hh)) :
    (annIdentF2 fe n ar : AM RState Bool) σ = .ok (false, σ) := by
  have hf := find_run hI fe σ n
  unfold annIdentF2
  cases e : fe.findV σ.store n with
  | none => rw [e] at hf; rm_simp [hf]
  | some c =>
    rw [e] at hf
    cases c with
    | defnInfo cv v hh => exact absurd e (h cv v hh)
    | _ => rm_simp [hf]

theorem ai_def (fe : EnvV) {n ar : Nat} {σ : RState} {cv : CValH} {v : Handle} {hh : ConLeche.ReducibilityHint}
    (h : fe.findV σ.store n = some (.defnInfo cv v hh)) :
    (annIdentF2 fe n ar : AM RState Bool) σ = (annIdentValF2 fe cv.levelParams ar v : AM RState Bool) σ := by
  have hf := find_run hI fe σ n
  rw [h] at hf
  unfold annIdentF2
  rm_simp [hf]

/-! ## `annIdentValF2` -/

theorem aiv_len (fe : EnvV) {lps : List Handle} {ar v : Nat} {σ : RState} (h : lps.length ≠ 1) :
    (annIdentValF2 fe lps ar v : AM RState Bool) σ = .ok (false, σ) := by
  unfold annIdentValF2
  rm_simp [h]

theorem aiv_nlam (fe : EnvV) {lps : List Handle} {ar v : Nat} {σ : RState} {vv : NodeE} (h1 : lps.length = 1)
    (hv : σ.store.viewE? v = some vv) (hn : etag vv ≠ .lam) :
    (annIdentValF2 fe lps ar v : AM RState Bool) σ = .ok (false, σ) := by
  have ht := tagOf_run hI hv
  have hn' : (etag vv == ETag.lam) = false := by simp [hn]
  unfold annIdentValF2
  rm_simp [h1, ht, hn']

theorem aiv_nsort (fe : EnvV) {lps : List Handle} {ar v ty b : Nat} {σ : RState} {vt : NodeE}
    (h1 : lps.length = 1) (hv : σ.store.viewE? v = some (.lam ty b)) (ht : σ.store.viewE? ty = some vt)
    (hn : etag vt ≠ .sort) :
    (annIdentValF2 fe lps ar v : AM RState Bool) σ = .ok (false, σ) := by
  have htv : (tagOf v : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hv
  have htt := tagOf_run hI ht
  have hn' : (etag vt == ETag.sort) = false := by simp [hn]
  unfold annIdentValF2
  rm_simp [h1, htv, htt, hn', viewBind_def, getStore_run, hI.store, hv]

theorem aiv_nparam (fe : EnvV) {lps : List Handle} {ar v ty b u : Nat} {σ : RState} {lu : NodeL}
    (h1 : lps.length = 1) (hv : σ.store.viewE? v = some (.lam ty b)) (ht : σ.store.viewE? ty = some (.sort u))
    (hu : σ.store.viewL? u = some lu) (hn : ∀ p, lu ≠ .param p) :
    (annIdentValF2 fe lps ar v : AM RState Bool) σ = .ok (false, σ) := by
  have htv : (tagOf v : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hv
  have htt : (tagOf ty : AM RState ETag) σ = .ok (.sort, σ) := tagOf_run hI ht
  unfold annIdentValF2
  rm_simp [h1, htv, htt, viewBind_def, viewSort_def, viewL_def, getStore_run, hI.store, hv, ht, hu]

theorem aiv_param (fe : EnvV) {lps : List Handle} {ar v ty b u p' : Nat} {σ : RState}
    (h1 : lps.length = 1) (hv : σ.store.viewE? v = some (.lam ty b)) (ht : σ.store.viewE? ty = some (.sort u))
    (hu : σ.store.viewL? u = some (.param p')) :
    (annIdentValF2 fe lps ar v : AM RState Bool) σ =
      (annIdentBodyF2 fe (lps.getD 0 default) p' ar b : AM RState Bool) σ := by
  have htv : (tagOf v : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hv
  have htt : (tagOf ty : AM RState ETag) σ = .ok (.sort, σ) := tagOf_run hI ht
  unfold annIdentValF2
  rm_simp [h1, htv, htt, viewBind_def, viewSort_def, viewL_def, getStore_run, hI.store, hv, ht, hu]

/-! ## `annIdentBodyF2` -/

theorem aib_nar (fe : EnvV) {p p' ar b : Nat} {σ : RState} (h1 : ar ≠ 1) (h2 : ar ≠ 2) :
    (annIdentBodyF2 fe p p' ar b : AM RState Bool) σ = .ok (false, σ) := by
  unfold annIdentBodyF2
  rm_simp [h1, h2]

theorem aib1_nbvar (fe : EnvV) {p p' b : Nat} {σ : RState} {vb : NodeE} (hb : σ.store.viewE? b = some vb)
    (hn : etag vb ≠ .bvar) :
    (annIdentBodyF2 fe p p' 1 b : AM RState Bool) σ = .ok (false, σ) := by
  have ht := tagOf_run hI hb
  have hn' : (etag vb == ETag.bvar) = false := by simp [hn]
  unfold annIdentBodyF2
  rm_simp [ht, hn']

theorem aib1_j (fe : EnvV) {p p' b j : Nat} {σ : RState} (hb : σ.store.viewE? b = some (.bvar j)) (hj : j ≠ 0) :
    (annIdentBodyF2 fe p p' 1 b : AM RState Bool) σ = .ok (false, σ) := by
  have ht : (tagOf b : AM RState ETag) σ = .ok (.bvar, σ) := tagOf_run hI hb
  unfold annIdentBodyF2
  rm_simp [ht, viewBVar_def, getStore_run, hI.store, hb, hj]

theorem aib1_yes (fe : EnvV) {p p' b : Nat} {σ : RState} (hb : σ.store.viewE? b = some (.bvar 0)) :
    (annIdentBodyF2 fe p p' 1 b : AM RState Bool) σ = .ok (p == p', σ) := by
  have ht : (tagOf b : AM RState ETag) σ = .ok (.bvar, σ) := tagOf_run hI hb
  unfold annIdentBodyF2
  rm_simp [ht, viewBVar_def, getStore_run, hI.store, hb]

theorem aib2_nlam (fe : EnvV) {p p' b : Nat} {σ : RState} {vb : NodeE} (hb : σ.store.viewE? b = some vb)
    (hn : etag vb ≠ .lam) :
    (annIdentBodyF2 fe p p' 2 b : AM RState Bool) σ = .ok (false, σ) := by
  have ht := tagOf_run hI hb
  have hn' : (etag vb == ETag.lam) = false := by simp [hn]
  unfold annIdentBodyF2
  rm_simp [ht, hn']

theorem aib2_nbvar (fe : EnvV) {p p' b D c : Nat} {σ : RState} {vc : NodeE}
    (hb : σ.store.viewE? b = some (.lam D c)) (hc : σ.store.viewE? c = some vc) (hn : etag vc ≠ .bvar) :
    (annIdentBodyF2 fe p p' 2 b : AM RState Bool) σ = .ok (false, σ) := by
  have htb : (tagOf b : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hb
  have htc := tagOf_run hI hc
  have hn' : (etag vc == ETag.bvar) = false := by simp [hn]
  unfold annIdentBodyF2
  rm_simp [htb, htc, hn', viewBind_def, getStore_run, hI.store, hb]

theorem aib2_j (fe : EnvV) {p p' b D c j : Nat} {σ : RState}
    (hb : σ.store.viewE? b = some (.lam D c)) (hc : σ.store.viewE? c = some (.bvar j)) (hj : j ≠ 1) :
    (annIdentBodyF2 fe p p' 2 b : AM RState Bool) σ = .ok (false, σ) := by
  have htb : (tagOf b : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hb
  have htc : (tagOf c : AM RState ETag) σ = .ok (.bvar, σ) := tagOf_run hI hc
  unfold annIdentBodyF2
  rm_simp [htb, htc, hj, viewBind_def, viewBVar_def, getStore_run, hI.store, hb, hc]

theorem aib2_p (fe : EnvV) {p p' b D c : Nat} {σ : RState}
    (hb : σ.store.viewE? b = some (.lam D c)) (hc : σ.store.viewE? c = some (.bvar 1)) (hp : p ≠ p') :
    (annIdentBodyF2 fe p p' 2 b : AM RState Bool) σ = .ok (false, σ) := by
  have htb : (tagOf b : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hb
  have htc : (tagOf c : AM RState ETag) σ = .ok (.bvar, σ) := tagOf_run hI hc
  unfold annIdentBodyF2
  rm_simp [htb, htc, hp, viewBind_def, viewBVar_def, getStore_run, hI.store, hb, hc]

theorem aib2_go (fe : EnvV) {p b D c z : Nat} {σ σ1 : RState}
    (hb : σ.store.viewE? b = some (.lam D c)) (hc : σ.store.viewE? c = some (.bvar 1))
    (hz : (internBVarEF2 0 : AM RState Handle) σ = .ok (z, σ1)) :
    (annIdentBodyF2 fe p p 2 b : AM RState Bool) σ =
      if D = z then .ok (true, σ1) else (annWitnessMkF2 fe D : AM RState Bool) σ1 := by
  have htb : (tagOf b : AM RState ETag) σ = .ok (.lam, σ) := tagOf_run hI hb
  have htc : (tagOf c : AM RState ETag) σ = .ok (.bvar, σ) := tagOf_run hI hc
  unfold annIdentBodyF2
  rm_simp [htb, htc, viewBind_def, viewBVar_def, getStore_run, hI.store, hb, hc, hz]
  by_cases e : D = z
  · simp [e]; rfl
  · simp [e]

/-! ## `annWitnessMkF2` -/

theorem aw_nconst (fe : EnvV) {D : Nat} {σ : RState} {vD : NodeE} (hD : σ.store.viewE? D = some vD)
    (hn : etag vD ≠ .const) :
    (annWitnessMkF2 fe D : AM RState Bool) σ = .ok (false, σ) := by
  have ht := tagOf_run hI hD
  have hn' : (etag vD == ETag.const) = false := by simp [hn]
  unfold annWitnessMkF2
  rm_simp [ht, hn']

theorem aw_nzero (fe : EnvV) {D n us : Nat} {σ : RState} {l : List Handle}
    (hD : σ.store.viewE? D = some (.const n us)) (hu : σ.store.viewLs? us = some l) (hl : l.length ≠ 0) :
    (annWitnessMkF2 fe D : AM RState Bool) σ = .ok (false, σ) := by
  have ht : (tagOf D : AM RState ETag) σ = .ok (.const, σ) := tagOf_run hI hD
  unfold annWitnessMkF2
  rm_simp [ht, viewConst_def, viewLsLen_def, getStore_run, hI.store, hD, Store.lsLen?, hu]

theorem aw_go (fe : EnvV) {D n us s m : Nat} {σ σ2 σ3 : RState}
    (hD : σ.store.viewE? D = some (.const n us)) (hu : σ.store.viewLs? us = some [])
    (hs : (internSMkF2 "missing" : AM RState Handle) σ = .ok (s, σ2))
    (hm : (internNNodeF2 (.str n s) : AM RState Handle) σ2 = .ok (m, σ3)) :
    (annWitnessMkF2 fe D : AM RState Bool) σ =
      .ok ((match fe.findV σ3.store m with
        | some c => c.toConstantVal.type == D && c.toConstantVal.levelParams.length == 0
        | none => false), σ3) := by
  have ht : (tagOf D : AM RState ETag) σ = .ok (.const, σ) := tagOf_run hI hD
  have hf := find_run hI fe σ3 m
  unfold annWitnessMkF2
  rm_simp [ht, viewConst_def, viewLsLen_def, getStore_run, hI.store, hD, Store.lsLen?, hu, hs, hm, hf]
  cases fe.findV σ3.store m with
  | none => rfl
  | some c =>
    by_cases e : c.toConstantVal.type = D
    · simp [e]; rfl
    · have e' : (c.toConstantVal.type == D) = false := by simp [e]
      simp [e, e']; rfl

end Runs

/-! ## The interns -/

section InternsF2

theorem intern_run (hst : ∀ s, I.store s = s.store) (hset : ∀ s st, I.setStore s st = { s with store := st })
    {v : Node} {σ : RState} {h : Handle} {st' : Store} (hm : σ.store.intern2 v = some (h, st')) :
    (internF2 v : AM RState Handle) σ = .ok (h, { σ with store := st' }) := by
  rw [intern_def]
  rm_simp [getStore_run, hst, hm, setStore, hset]

theorem internMk_run (hst : ∀ s, I.store s = s.store) (hset : ∀ s st, I.setStore s st = { s with store := st })
    {v : Node} {σ : RState} {h : Handle} {st' : Store} (hm : σ.store.internC2 v = some (h, st')) :
    (internMkF2 v : AM RState Handle) σ = .ok (h, { σ with store := st' }) := by
  rw [internMk_def]
  rm_simp [getStore_run, hst, hm, setStore, hset]

theorem runW_inv {α : Type} {f : Store → Option (α × Store)} {σ σ' : RState} {a : α}
    (h : Red.runW f σ = .ok (a, σ')) : ∃ st', f σ.store = some (a, st') ∧ σ' = { σ with store := st' } := by
  cases e : f σ.store with
  | none =>
    have : Red.runW f σ = .error .exhausted := by rm_simp [Red.runW, e]
    rw [this] at h; cases h
  | some p =>
    obtain ⟨a', st'⟩ := p
    have : Red.runW f σ = .ok (a', { σ with store := st' }) := by rm_simp [Red.runW, e]
    rw [this] at h
    cases h
    exact ⟨st', rfl, rfl⟩

/-- `st_intern_str`'s knot-form model (pad-first `internSC2`) is H2's `internSMkF2` (the chunk-maker site of
`annWitnessMkF2`) at a context on the state's store. -/
theorem runW_internS (hst : ∀ s, I.store s = s.store) (hset : ∀ s st, I.setStore s st = { s with store := st })
    {x : String} {σ σ' : RState} {v : Handle} (h : Red.runW (·.internSC2 x) σ = .ok (v, σ')) :
    (internSMkF2 x : AM RState Handle) σ = .ok (v, σ') := by
  obtain ⟨st', hf, rfl⟩ := runW_inv h
  exact internMk_run hst hset hf

/-- `st_mk_nstr`'s knot-form model is M4b's `internNNodeF2 (.str p s)` at a context on the state's store. -/
theorem runW_mkNStr (hst : ∀ s, I.store s = s.store) (hset : ∀ s st, I.setStore s st = { s with store := st })
    {p s : Handle} {σ σ' : RState} {v : Handle} (h : Red.runW (·.mkNStr2 p s) σ = .ok (v, σ')) :
    (internNNodeF2 (.str p s) : AM RState Handle) σ = .ok (v, σ') := by
  obtain ⟨st', hf, rfl⟩ := runW_inv h
  exact intern_run hst hset hf

end InternsF2

end ConLecheX86.F2.Prove.F11.Iota.AnnIdentM
