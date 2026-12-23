module

public import ConLecheX86.M2.EnvGrow
public import ConLecheX86.M2.Defs
public import ConLecheX86.M4a.HeadEnv
public import ConLeche.Verify.Cached.PureRun

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Kept

variable {pins : List NatOpPinSet}

/-! ## The invariant -/

/-- **The fold invariant of the kept results**: `StoredFactsT`, and every stored table's
constructor stored as a constructor (so that a table shadowed under its name keeps the fact too). -/
structure Facts (E : Env) : Prop where
  stored : StoredFacts E
  /-- what the records' own checks say of the names and of every stored table -/
  tables : HeadEnv E
  /-- every stored term resolves with `Char.ofNat` asked at a string literal -/
  res : StoredResT E

/-- The stored facts the kept results rest on. -/
theorem Facts.storedT {E : Env} (h : Facts E) : StoredFactsT E := StoredFactsT.of h.stored h.res

theorem isCtorAt_spec {E : Env} {n : Name} (h : isCtorAt E n = true) :
    ∃ cvj cnP cnF T, E.find? n = some (.ctorInfo cvj cnP cnF T) := by
  unfold isCtorAt at h
  split at h
  · next cv a b T heq => exact ⟨_, _, _, _, heq⟩
  · exact nomatch h

theorem natTrio_of_B {E : Env} (h : natTrioB E = true) :
    (E.find? natName).isSome = true ∨ (E.find? natZeroName).isSome = true ∨
        (E.find? natSuccName).isSome = true →
      (E.find? natName).isSome = true ∧ (E.find? natZeroName).isSome = true ∧
        (E.find? natSuccName).isSome = true := by
  revert h; unfold natTrioB
  generalize (E.find? natName).isSome = a; generalize (E.find? natZeroName).isSome = b
  generalize (E.find? natSuccName).isSome = c
  cases a <;> cases b <;> cases c <;> simp

/-- The same from the fact to the test. -/
theorem natTrioB_of {E : Env}
    (h : (E.find? natName).isSome = true ∨ (E.find? natZeroName).isSome = true ∨ (E.find? natSuccName).isSome = true →
      (E.find? natName).isSome = true ∧ (E.find? natZeroName).isSome = true ∧ (E.find? natSuccName).isSome = true) : natTrioB E = true := by
  revert h; unfold natTrioB
  generalize (E.find? natName).isSome = a; generalize (E.find? natZeroName).isSome = b
  generalize (E.find? natSuccName).isSome = c
  cases a <;> cases b <;> cases c <;> simp

theorem bool_of_B {E : Env} (h : boolB E = true) :
    (E.find? natBeqName).isSome = true ∨ (E.find? natBleName).isSome = true →
      (E.find? boolTrueName).isSome = true ∧ (E.find? boolFalseName).isSome = true := by
  revert h; unfold boolB
  generalize (E.find? natBeqName).isSome = a; generalize (E.find? natBleName).isSome = b
  generalize (E.find? boolTrueName).isSome = c; generalize (E.find? boolFalseName).isSome = e
  cases a <;> cases b <;> cases c <;> cases e <;> simp

theorem Facts.empty : Facts Env.empty where
  stored :=
    { wf := Semantics.EnvWF.empty
      natTrio := by intro h; simp [Env.find?, Env.empty] at h
      recCtors := RecCtorsStored.empty
      tableCtors := by intro T tbl h; simp [Env.findTable?, Env.find?, Env.empty] at h
      boolCtors := by intro h; simp [Env.find?, Env.empty] at h }
  tables := HeadEnv.empty
  res := ⟨by intro c hc; simp [Env.empty] at hc, by intro t ht; simp [Env.empty] at ht⟩

/-- **The invariant after a push, from the check on what was pushed** (the general form: any push of
constants `L` and tables `Q` that keeps the old lookups and the well-formedness; the machine's install
link gives these for the handle form of the check). -/
theorem Facts.of_push {E E' : Env} {L : List ConstantInfo} {Q : List ProjTable} (hF : Facts E)
    (hwf : EnvWF E') (hpush : E' = E.pushDelta L Q)
    (hfind : ∀ n ci, E.find? n = some ci → E'.find? n = some ci)
    (hN : natTrioB E' = true) (hB : boolB E' = true) (hR : ∀ c ∈ L, recRulesB E' c = true)
    (hT : HeadEnv E')
    (hRL : ∀ c ∈ L, ConstResT E' c) (hRQ : ∀ t ∈ Q, ∀ b ∈ t.bodies, ResT E' b) : Facts E' := by
  have hsome : ∀ n, (E.find? n).isSome = true → (E'.find? n).isSome = true := fun n hn => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hfind _ _ hci]; rfl
  refine ⟨⟨hwf, natTrio_of_B hN, ?_, ?_, bool_of_B hB⟩, hT, ⟨?_, ?_⟩⟩
  ·
    intro n cv mI rP isK rules hf r hr
    rw [hpush, find?_pushDelta] at hf
    cases hl : L.reverse.find? (·.name == n) with
    | some c =>
      rw [hl] at hf
      obtain rfl := Option.some.inj hf
      have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hl)
      have := hR _ hmem
      simp only [recRulesB, List.all_eq_true] at this
      obtain ⟨cvj, cnP, cnF, T, hct⟩ := isCtorAt_spec (this r hr)
      exact ⟨cvj, cnP, cnF, T, hct⟩
    | none =>
      rw [hl] at hf
      obtain ⟨cvj, cnP, cnF, T, hct⟩ := hF.stored.recCtors n cv mI rP isK rules hf r hr
      exact ⟨cvj, cnP, cnF, T, hfind _ _ hct⟩
  ·
    intro T tbl hf
    have hmem : tbl ∈ E'.tables := by
      unfold Env.findTable? at hf
      split at hf
      · exact List.mem_of_find?_eq_some hf
      · exact nomatch hf
    obtain ⟨_, _, _, _, hc⟩ := hT.tab tbl hmem
    rw [hc]; rfl
  · intro c hc
    rw [hpush] at hc
    simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at hc
    rcases hc with hq | ho
    · exact hRL c hq
    · exact (hF.res.consts c ho).mono hsome
  · intro t ht b hb
    rw [hpush] at ht
    simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at ht
    rcases ht with hq | ho
    · exact hRQ t hq b hb
    · exact resolves_mono hsome (hF.res.tables t ho b hb)

section Lift

variable {E E' : Env} (hx : EnvExtT E E')
include hx

theorem res_ext {e : Expr} (he : ResT E e) : ResT E' e :=
  resolves_mono (fun n hn => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hx.find n ci hci]; rfl) he

end Lift

end ConLecheX86.Link.Kept
