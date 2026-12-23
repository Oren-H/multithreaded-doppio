import ConLecheX86.M4b.Install
import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Blk.InstallDeclKeep

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Drv.BlockConstNames

variable {σ : Type} [IndCtx σ]

/-! ## Two inversions of the monad -/

omit [IndCtx σ] in
private theorem bok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun q => f q.1 q.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok q => obtain ⟨a, s₁⟩ := q; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
private theorem pok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-! ## The three groups -/

private theorem blockFormers_go_cv {p : BlockShape} {isRec : Bool} :
    ∀ (ds : List CValH) (k : Nat) {s s' : σ} {L : List CInfoH},
      ((ds.zipIdx k).mapM (fun (cv, i) => do
          pure (CInfoH.indInfo cv (← blockCapsAt p i isRec))) : AM σ (List CInfoH))
        s = .ok (L, s') →
      ∀ c ∈ L, c.cv ∈ ds
  | [], k, s, s', L, hrun => by
    simp only [List.zipIdx_nil, List.mapM_nil] at hrun
    obtain ⟨rfl, -⟩ := pok hrun
    intro c hc
    exact absurd hc (by simp)
  | d :: ds, k, s, s', L, hrun => by
    simp only [List.zipIdx_cons, List.mapM_cons] at hrun
    obtain ⟨ci, s1, k1, z1⟩ := bok hrun
    obtain ⟨caps, s2, -, z2⟩ := bok k1
    obtain ⟨rfl, rfl⟩ := pok z2
    obtain ⟨cis, s3, k3, z3⟩ := bok z1
    obtain ⟨rfl, rfl⟩ := pok z3
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (blockFormers_go_cv ds (k + 1) k3 c hc)

/-- **Every former's constant value is a member's declared one.** -/
theorem blockFormers_cv {p : BlockShape} {isRec : Bool} {s s' : σ} {L : List CInfoH}
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) s = .ok (L, s')) :
    ∀ c ∈ L, c.cv ∈ p.members.map (·.declared) := by
  simp only [blockFormers] at hrun
  exact blockFormers_go_cv _ 0 hrun

theorem blockCtors_cv {p : BlockShape} : ∀ c ∈ blockCtors p, c.cv ∈ p.allCtors.map (·.1) := by
  intro c hc
  simp only [blockCtors, BlockShape.ctorGroups, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨g, ⟨ms, hms, rfl⟩, cc, hcc, rfl⟩ := hc
  have hall : cc ∈ p.allCtors := List.mem_flatten.2 ⟨ms.ctors, List.mem_map.2 ⟨ms, hms, rfl⟩, hcc⟩
  exact List.mem_map.2 ⟨cc, hall, rfl⟩

theorem blockRecs_cv {p : BlockShape} :
    ∀ (rcs : List RecShape) {s s' : σ} {L : List CInfoH},
      (blockRecs p rcs : AM σ (List CInfoH)) s = .ok (L, s') →
      ∀ c ∈ L, c.cv ∈ rcs.map (·.cvR)
  | [], s, s', L, hrun => by
    simp only [blockRecs] at hrun
    obtain ⟨rfl, -⟩ := pok hrun
    intro c hc
    exact absurd hc (by simp)
  | rc :: rcs, s, s', L, hrun => by
    simp only [blockRecs] at hrun
    obtain ⟨f, s1, -, z1⟩ := bok hrun
    obtain ⟨rest, s2, k2, z2⟩ := bok z1
    obtain ⟨rfl, rfl⟩ := pok z2
    intro c hc
    rw [List.map_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (blockRecs_cv rcs k2 c hc)

/-- **`blockConstants`' three runs**: the formers' run, the recursors' run, and the answer as the three
groups in order. -/
theorem blockConstants_runs {p : BlockShape} {cs : List CInfoH} {s s' : σ}
    (hrun : (blockConstants p : AM σ (List CInfoH)) s = .ok (cs, s')) :
    ∃ (isRec : Bool) (fs recs : List CInfoH) (s1 s2 : σ),
      (blockFormers p isRec : AM σ (List CInfoH)) s1 = .ok (fs, s2) ∧
        (blockRecs p p.recs : AM σ (List CInfoH)) s2 = .ok (recs, s') ∧
          cs = fs ++ blockCtors p ++ recs := by
  simp only [blockConstants] at hrun
  obtain ⟨isRec, s1, -, z1⟩ := bok hrun
  obtain ⟨fs, s2, k2, z2⟩ := bok z1
  obtain ⟨recs, s3, k3, z3⟩ := bok z2
  obtain ⟨rfl, rfl⟩ := pok z3
  exact ⟨isRec, fs, recs, s1, s2, k2, k3, rfl⟩

theorem blockConstants_names {p : BlockShape} {cs : List CInfoH} {s s' : σ}
    (hrun : (blockConstants p : AM σ (List CInfoH)) s = .ok (cs, s')) :
    ∀ c ∈ cs, c.cv.name ∈
      p.members.map (·.declared.name) ++ p.allCtors.map (·.1.name) ++ p.recs.map (·.cvR.name) := by
  intro c hc
  obtain ⟨isRec, fs, recs, s1, s2, hfs, hrecs, rfl⟩ := blockConstants_runs hrun
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨ms, hms, he⟩ := List.mem_map.1 (blockFormers_cv hfs c hc)
      exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
        (List.mem_map.2 ⟨ms, hms, congrArg CValH.name he⟩))))
    · obtain ⟨cc, hcc, he⟩ := List.mem_map.1 (blockCtors_cv c hc)
      exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨cc, hcc, congrArg CValH.name he⟩))))
  · obtain ⟨rc, hrc, he⟩ := List.mem_map.1 (blockRecs_cv p.recs hrecs c hc)
    exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨rc, hrc, congrArg CValH.name he⟩))

/-! ## The declaration keeping at a tier -/

theorem dk_blockConstants (T : ConLecheX86.Prove.F11.TierI) (p : BlockShape) :
    ConLecheX86.Prove.F11.DeclKeepA.DK (@blockConstants RState T.I p) := by
  have L : @ConLecheX86.Link.Rerun.StLaws RState T.I :=
    letI : IndCtx RState := T.I
    { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
      get_set := fun s => by rw [T.setStore_eq, T.store_eq]
      set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
      store_bump := T.store_bumpGen
      bump_setStore := T.bumpGen_setStore }
  intro s v s' hr
  have hk := @ConLecheX86.Prove.F11.Blk.InstKeep.declKeep_blockConstants RState T.I L p s s' v hr
  rwa [T.store_eq, T.store_eq] at hk

end ConLecheX86.Prove.F11.Drv.BlockConstNames
