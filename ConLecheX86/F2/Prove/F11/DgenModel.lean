-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

section Monad

variable {σ : Type}

/-! ## The monad: a successful bind is a successful first step and a successful rest -/

theorem gm_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem gm_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **A successful `mapM` has one answer per element** (S8: `ms2.mapM (classFormerTy ..)`, `GOK.nformers`). -/
theorem gm_mapM_length {α β : Type} (f : α → AM σ β) :
    ∀ (xs : List α) {ys : List β} {s s' : σ}, xs.mapM f s = .ok (ys, s') → ys.length = xs.length
  | [], ys, s, s', h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h; rfl
  | x :: xs, ys, s, s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨zs, s₂, hz, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    simp [gm_mapM_length f xs hz]

end Monad

section Stages

variable {σ : Type} {I : IndCtx σ}

/-! ## S2: `classStreamRecs`' value -/

/-! ## S5: `classesNfs` keeps the classes, fills their table entries -/

/-- **`classesNfs` answers one class per class, each the class with its table entries `es` filled in**: every
field but `nfs` kept (`ind`, `lvls`, `member`, `ds`, `pfvs`, `ctors`, ...). -/
theorem gm_nfs (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (tbl : List NestCtorNf) :
    ∀ (ms : List TargetMajor) {ms2 : List TargetMajor} {s s' : σ},
      @classesNfsF2 σ I mode fe p fts tbl ms s = .ok (ms2, s') →
        ∃ ess : List (List NestCtorNf), ess.length = ms.length ∧
          ms2 = List.zipWith (fun M esF2 => { M with nfs := esF2 }) ms ess
  | [], ms2, s, s', h => by
    simp only [classesNfsF2] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    exact ⟨[], rfl, rfl⟩
  | M :: ms, ms2, s, s', h => by
    simp only [classesNfsF2] at h
    obtain ⟨esF2, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨rest, s₂, hr, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms hr
    exact ⟨esF2 :: ess, by simp [hl], rfl⟩

/-- **`|ms2| = |ms|`** (`Prog .fc`'s length, RD_NCLS the count of both). -/
theorem gm_nfs_length {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ}
    (h : @classesNfsF2 σ I mode fe p fts tbl ms s = .ok (ms2, s')) : ms2.length = ms.length := by
  obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms h
  simp [List.length_zipWith, hl]

/-- **Class `c` of `ms2` is class `c` of `ms` with its table entries** (`ib_class_former_ty`'s `member`, `ind`,
`lvls`; the TMAJ records' fields). -/
theorem gm_nfs_get {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ}
    (h : @classesNfsF2 σ I mode fe p fts tbl ms s = .ok (ms2, s')) (c : Nat) (hc : c < ms.length)
    (hc2 : c < ms2.length) : ms2[c] = { ms[c] with nfs := (ms2[c]).nfs } := by
  obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms h
  simp [List.getElem_zipWith]

/-- **Every class of `ms2` is a class of `ms` with its table entries.** -/
theorem gm_nfs_mem {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ}
    (h : @classesNfsF2 σ I mode fe p fts tbl ms s = .ok (ms2, s')) :
    ∀ M2 ∈ ms2, ∃ M ∈ ms, M2 = { M with nfs := M2.nfs } := by
  intro M2 hM2
  obtain ⟨c, hc2, rfl⟩ := List.getElem_of_mem hM2
  have hc : c < ms.length := gm_nfs_length h ▸ hc2
  exact ⟨ms[c], List.getElem_mem hc, gm_nfs_get h c hc hc2⟩

/-! ## S6: `classesCtors`, one list per class -/

/-! ## S9, S10: the elimination level -/

/-! ## S14: `classRecTysOk`, one generated constant per recursor -/

end Stages

/-! ## S15, S17: the rule-less recursors pushed, and popped again -/

/-! ## S12: the prefix, `|params| + |slots|` binders -/

section Prefix

variable {σ : Type} {I : IndCtx σ}

/-- The slots' binders: one per slot. -/
theorem gm_slotsGo_length (g : ClassGen) :
    ∀ (sls : List ClassSlot) (n : Nat) {r : List Handle} {s s' : σ},
      @ClassGen.prefixBinders.slotsGoF2 σ I g n sls s = .ok (some r, s') → r.length = sls.length
  | [], n, r, s, s', h => by
    simp only [ClassGen.prefixBinders.slotsGoF2] at h
    have := (gm_pure_ok h).1
    cases this; rfl
  | sl :: sls, n, r, s, s', h => by
    rcases sl with key | ⟨c, C, ihs⟩
    · simp only [ClassGen.prefixBinders.slotsGoF2] at h
      obtain ⟨ty?, s₁, -, h⟩ := gm_bind_ok h
      cases ty? with
      | none =>
        have := (gm_pure_ok h).1
        cases this
      | some ty =>
        obtain ⟨rest?, s₂, hr, h⟩ := gm_bind_ok h
        cases rest? with
        | none =>
          have := (gm_pure_ok h).1
          cases this
        | some rest =>
          have := (gm_pure_ok h).1
          cases this
          simp [gm_slotsGo_length g sls (n + 1) hr]
    · simp only [ClassGen.prefixBinders.slotsGoF2] at h
      cases hf : (g.ctors.getD c []).find? (·.cv.name == C) with
      | none =>
        rw [hf] at h
        obtain ⟨ty?, s₁, -, h⟩ := gm_bind_ok h
        cases ty? with
        | none =>
          have := (gm_pure_ok h).1
          cases this
        | some ty =>
          obtain ⟨rest?, s₂, hr, h⟩ := gm_bind_ok h
          cases rest? with
          | none =>
            have := (gm_pure_ok h).1
            cases this
          | some rest =>
            have := (gm_pure_ok h).1
            cases this
            simp [gm_slotsGo_length g sls (n + 1) hr]
      | some x =>
        rw [hf] at h
        obtain ⟨ty?, s₁, -, h⟩ := gm_bind_ok h
        cases ty? with
        | none =>
          have := (gm_pure_ok h).1
          cases this
        | some ty =>
          obtain ⟨rest?, s₂, hr, h⟩ := gm_bind_ok h
          cases rest? with
          | none =>
            have := (gm_pure_ok h).1
            cases this
          | some rest =>
            have := (gm_pure_ok h).1
            cases this
            simp [gm_slotsGo_length g sls (n + 1) hr]

/-- **A prefix has `|params| + |slots|` binders**. -/
theorem gm_prefix_length {g : ClassGen} {pre : List Handle} {s s' : σ}
    (h : @ClassGen.prefixBindersF2 σ I g s = .ok (some pre, s')) : pre.length = g.params.length + g.slots.length := by
  simp only [ClassGen.prefixBindersF2] at h
  obtain ⟨pbs, s₁, hp, h⟩ := gm_bind_ok h
  obtain ⟨sbs?, s₂, hs, h⟩ := gm_bind_ok h
  cases sbs? with
  | none =>
    have := (gm_pure_ok h).1
    cases this
  | some sbs =>
    have := (gm_pure_ok h).1
    cases this
    simp [gm_mapM_length _ g.params hp, gm_slotsGo_length g g.slots 0 hs]

end Prefix

end ConLecheX86.F2.Prove.F11.Dgen
