import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Compose.TierF11

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Prove.F11.BelowKeep.QuotAtX

structure Walks : Prop where
  name : ∀ (st : Store) (N : Name) (h : Handle) (st' : Store),
    internNameT st N = some (h, st') → ExtTop st st'
  level : ∀ (st : Store) (u : Level) (h : Handle) (st' : Store),
    internLevelT st u = some (h, st') → ExtTop st st'
  expr : ∀ (st : Store) (e : Expr) (h : Handle) (st' : Store),
    internExprT st e = some (h, st') → ExtTop st st'
  list : ∀ {α β : Type} (f : Store → α → Option (β × Store)),
    (∀ (st : Store) (a : α) (b : β) (st' : Store), f st a = some (b, st') → ExtTop st st') →
    ∀ (st : Store) (as : List α) (bs : List β) (st' : Store),
      internListT f st as = some (bs, st') → ExtTop st st'

variable (W : Walks)

include W in
/-- **A constant value's intern extends the store.** -/
theorem internCVT_extTop {st st' : Store} {cv : ConstantVal} {c : CValH}
    (hi : internCVT st cv = some (c, st')) : ExtTop st st' := by
  simp only [internCVT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨n, st₁, h1, ps, st₂, h2, t, st₃, h3, rfl, rfl⟩ := hi
  exact ((W.name _ _ _ _ h1).trans (W.list internNameT W.name _ _ _ _ h2)).trans (W.expr _ _ _ _ h3)

include W in
/-- **A firing mode's intern extends the store.** -/
theorem internFireT_extTop {st st' : Store} {F : RecRuleFire} {f : RecRuleFireH}
    (hi : internFireT st F = some (f, st')) : ExtTop st st' := by
  cases F with
  | plain =>
    simp only [internFireT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ExtTop.refl _
  | nested lv ps =>
    simp only [internFireT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (W.list internLevelT W.level _ _ _ _ h1).trans (W.list internExprT W.expr _ _ _ _ h2)
  | levels lv =>
    simp only [internFireT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    exact W.list internLevelT W.level _ _ _ _ h1

include W in
/-- **A recursor rule's intern extends the store.** -/
theorem internRuleT_extTop {st st' : Store} {R : RecRule} {r : RecRuleH}
    (hi : internRuleT st R = some (r, st')) : ExtTop st st' := by
  simp only [internRuleT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨c, st₁, h1, f, st₂, h2, x, st₃, h3, rfl, rfl⟩ := hi
  exact ((W.name _ _ _ _ h1).trans (internFireT_extTop W h2)).trans (W.expr _ _ _ _ h3)

include W in
/-- **An inductive's capabilities' intern extends the store.** -/
theorem internCapsT_extTop {st st' : Store} {C : IndCaps} {c : IndCapsH}
    (hi : internCapsT st C = some (c, st')) : ExtTop st st' := by
  simp only [internCapsT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
  exact (W.list internNameT W.name _ _ _ _ h1).trans (W.list internNameT W.name _ _ _ _ h2)

include W in
theorem internCIT_extTop {st st' : Store} {ci : ConstantInfo} {c : CInfoH}
    (hi : internCIT st ci = some (c, st')) : ExtTop st st' := by
  cases ci with
  | axiomInfo v =>
    simp only [internCIT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    exact internCVT_extTop W h1
  | defnInfo v x hh =>
    simp only [internCIT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans (W.expr _ _ _ _ h2)
  | thmInfo v =>
    simp only [internCIT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    exact internCVT_extTop W h1
  | indInfo v k =>
    simp only [internCIT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans (internCapsT_extTop W h2)
  | ctorInfo v nP nF T =>
    simp only [internCIT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans (W.name _ _ _ _ h2)
  | recInfo v mI rP isK rs =>
    simp only [internCIT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans
      (W.list internRuleT (fun _ _ _ _ h => internRuleT_extTop W h) _ _ _ _ h2)

include W in
/-- **`quotAtH` extends the store**: it reads `quotLiftedH` and `decNs`
and interns the pinned record with `internCIT`. -/
theorem quotAtH_extTop_of {st st' : Store} {k : QuotKind} {cv : CValH} {c : CInfoH}
    (hq : quotAtH st k cv = some (c, st')) : ExtTop st st' := by
  simp only [quotAtH, ConLecheX86.Link.obind_eq_some] at hq
  obtain ⟨_, _, _, _, hi⟩ := hq
  exact internCIT_extTop W hi

include W in
theorem quotAtH_extTop_at : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
    ConLecheX86.Compose.Tier.theColdM3.quotAtH st k cv = some (c, st') →
      ConLecheX86.Prove.F11.BelowKeep.ExtTop st st' :=
  fun _ _ _ _ _ hq => quotAtH_extTop_of W hq

end ConLecheX86.Prove.F11.BelowKeep.QuotAtX
