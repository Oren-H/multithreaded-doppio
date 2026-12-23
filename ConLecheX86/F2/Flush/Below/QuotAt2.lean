import ConLecheX86.F2.Flush.Below.Intern2Below
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Prove.F11.BelowKeep (ExtTop ExtTop.refl)

local macro "iX " h:term:max : term =>
  `((show ExtTop _ _ by first
      | exact ConLecheX86.F2.Prove.F11.BelowKeep.internC2_extTop $h
      | exact ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop $h))

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F11.BelowKeep.QuotAtX

structure Walks : Prop where
  name : ∀ (st : Store) (N : Name) (h : Handle) (st' : Store),
    internNameTF2 st N = some (h, st') → ExtTop st st'
  level : ∀ (st : Store) (u : Level) (h : Handle) (st' : Store),
    internLevelTF2 st u = some (h, st') → ExtTop st st'
  expr : ∀ (st : Store) (e : Expr) (h : Handle) (st' : Store),
    internExprTF2 st e = some (h, st') → ExtTop st st'
  list : ∀ {α β : Type} (f : Store → α → Option (β × Store)),
    (∀ (st : Store) (a : α) (b : β) (st' : Store), f st a = some (b, st') → ExtTop st st') →
    ∀ (st : Store) (as : List α) (bs : List β) (st' : Store),
      internListT f st as = some (bs, st') → ExtTop st st'

variable (W : Walks)

include W in
/-- **A constant value's intern extends the store.** -/
theorem internCVT_extTop {st st' : Store} {cv : ConstantVal} {c : CValH}
    (hi : internCVTF2 st cv = some (c, st')) : ExtTop st st' := by
  simp only [internCVTF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨n, st₁, h1, ps, st₂, h2, t, st₃, h3, rfl, rfl⟩ := hi
  exact ((W.name _ _ _ _ h1).trans (W.list internNameTF2 W.name _ _ _ _ h2)).trans (W.expr _ _ _ _ h3)

include W in
/-- **A firing mode's intern extends the store.** -/
theorem internFireT_extTop {st st' : Store} {F : RecRuleFire} {f : RecRuleFireH}
    (hi : internFireTF2 st F = some (f, st')) : ExtTop st st' := by
  cases F with
  | plain =>
    simp only [internFireTF2, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ExtTop.refl _
  | nested lv ps =>
    simp only [internFireTF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (W.list internLevelTF2 W.level _ _ _ _ h1).trans (W.list internExprTF2 W.expr _ _ _ _ h2)
  | levels lv =>
    simp only [internFireTF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    exact W.list internLevelTF2 W.level _ _ _ _ h1

include W in
/-- **A recursor rule's intern extends the store.** -/
theorem internRuleT_extTop {st st' : Store} {R : RecRule} {r : RecRuleH}
    (hi : internRuleTF2 st R = some (r, st')) : ExtTop st st' := by
  simp only [internRuleTF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨c, st₁, h1, f, st₂, h2, x, st₃, h3, rfl, rfl⟩ := hi
  exact ((W.name _ _ _ _ h1).trans (internFireT_extTop W h2)).trans (W.expr _ _ _ _ h3)

include W in
/-- **An inductive's capabilities' intern extends the store.** -/
theorem internCapsT_extTop {st st' : Store} {C : IndCaps} {c : IndCapsH}
    (hi : internCapsTF2 st C = some (c, st')) : ExtTop st st' := by
  simp only [internCapsTF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
  exact (W.list internNameTF2 W.name _ _ _ _ h1).trans (W.list internNameTF2 W.name _ _ _ _ h2)

include W in
theorem internCIT_extTop {st st' : Store} {ci : ConstantInfo} {c : CInfoH}
    (hi : internCITF2 st ci = some (c, st')) : ExtTop st st' := by
  cases ci with
  | axiomInfo v =>
    simp only [internCITF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    exact internCVT_extTop W h1
  | defnInfo v x hh =>
    simp only [internCITF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans (W.expr _ _ _ _ h2)
  | thmInfo v =>
    simp only [internCITF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    exact internCVT_extTop W h1
  | indInfo v k =>
    simp only [internCITF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans (internCapsT_extTop W h2)
  | ctorInfo v nP nF T =>
    simp only [internCITF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans (W.name _ _ _ _ h2)
  | recInfo v mI rP isK rs =>
    simp only [internCITF2, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    exact (internCVT_extTop W h1).trans
      (W.list internRuleTF2 (fun _ _ _ _ h => internRuleT_extTop W h) _ _ _ _ h2)

include W in
/-- **`quotAtHF2` extends the store**: it reads `quotLiftedH` and `decNs`
and interns the pinned record with `internCITF2`. -/
theorem quotAtH_extTop_of {st st' : Store} {k : QuotKind} {cv : CValH} {c : CInfoH}
    (hq : quotAtHF2 st k cv = some (c, st')) : ExtTop st st' := by
  simp only [quotAtHF2, ConLecheX86.Link.obind_eq_some] at hq
  obtain ⟨_, _, _, _, hi⟩ := hq
  exact internCIT_extTop W hi

include W in
theorem quotAtH_extTop_at : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
    quotAtHF2 st k cv = some (c, st') →
      ExtTop st st' :=
  fun _ _ _ _ _ hq => quotAtH_extTop_of W hq

end ConLecheX86.F2.Prove.F11.BelowKeep.QuotAtX

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F11.BelowKeep.PinnedX

/-- **The generic list intern extends the store** under a step that does. -/
theorem internListT_extTop {α β : Type} {f : Store → α → Option (β × Store)}
    (hf : ∀ {st st' : Store} {a : α} {b : β}, f st a = some (b, st') → ExtTop st st') :
    ∀ (l : List α) {st st' : Store} {bs : List β}, internListT f st l = some (bs, st') → ExtTop st st'
  | [], st, st', bs, hi => by
    simp only [internListT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ExtTop.refl _
  | a :: l, st, st', bs, hi => by
    simp only [internListT, ConLecheX86.Link.obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨b, st₁, h1, bs', st₂, h2, rfl, rfl⟩ := hi
    exact (hf h1).trans (internListT_extTop hf l h2)

/-- **`internNameTF2` extends the store** (component by component). -/
theorem internNameT_extTop : ∀ (N : Name) {st st' : Store} {h : Handle},
    internNameTF2 st N = some (h, st') → ExtTop st st'
  | .anonymous, st, st', h, hi => by
    simp only [internNameTF2] at hi
    exact (iX hi)
  | .str p s, st, st', h, hi => by
    simp only [internNameTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, sh, st₂, h2, h3⟩ := hi
    exact ((internNameT_extTop p h1).trans ((iX h2))).trans ((iX h3))
  | .num p k, st, st', h, hi => by
    simp only [internNameTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, h2⟩ := hi
    exact (internNameT_extTop p h1).trans ((iX h2))

/-- **`internLevelTF2` extends the store.** -/
theorem internLevelT_extTop : ∀ (u : Level) {st st' : Store} {h : Handle},
    internLevelTF2 st u = some (h, st') → ExtTop st st'
  | .zero, st, st', h, hi => by
    simp only [internLevelTF2] at hi
    exact (iX hi)
  | .succ u, st, st', h, hi => by
    simp only [internLevelTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internLevelT_extTop u h1).trans ((iX h2))
  | .max u v, st, st', h, hi => by
    simp only [internLevelTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internLevelT_extTop u h1).trans (internLevelT_extTop v h2)).trans ((iX h3))
  | .imax u v, st, st', h, hi => by
    simp only [internLevelTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internLevelT_extTop u h1).trans (internLevelT_extTop v h2)).trans ((iX h3))
  | .param n, st, st', h, hi => by
    simp only [internLevelTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internNameT_extTop n h1).trans ((iX h2))

/-- **The level LIST node.** -/
theorem internLsT_extTop {us : List Level} {st st' : Store} {h : Handle}
    (hi : internLsTF2 st us = some (h, st')) : ExtTop st st' := by
  simp only [internLsTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
  obtain ⟨hs, st₁, h1, h2⟩ := hi
  exact (internListT_extTop (fun hi => internLevelT_extTop _ hi) us h1).trans ((iX h2))

/-- **`internExprTF2` extends the store** (a tree walk, arm by arm). -/
theorem internExprT_extTop : ∀ (e : Expr) {st st' : Store} {h : Handle},
    internExprTF2 st e = some (h, st') → ExtTop st st'
  | .bvar i, st, st', h, hi => by
    simp only [internExprTF2] at hi
    exact (iX hi)
  | .fvar i t, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internExprT_extTop t h1).trans ((iX h2))
  | .sort u, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internLevelT_extTop u h1).trans ((iX h2))
  | .const n us, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internNameT_extTop n h1).trans (internLsT_extTop h2)).trans ((iX h3))
  | .app f y, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internExprT_extTop f h1).trans (internExprT_extTop y h2)).trans ((iX h3))
  | .lam t y, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internExprT_extTop t h1).trans (internExprT_extTop y h2)).trans ((iX h3))
  | .forallE t y, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internExprT_extTop t h1).trans (internExprT_extTop y h2)).trans ((iX h3))
  | .letE t y z, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, c, st₃, h3, h4⟩ := hi
    exact (((internExprT_extTop t h1).trans (internExprT_extTop y h2)).trans
      (internExprT_extTop z h3)).trans ((iX h4))
  | .lit (.natVal v), st, st', h, hi => by
    simp only [internExprTF2] at hi
    exact (iX hi)
  | .lit (.strVal s), st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact ((iX h1)).trans ((iX h2))
  | .lit (.byteArrayVal s), st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact ((iX h1)).trans ((iX h2))
  | .proj n i e, st, st', h, hi => by
    simp only [internExprTF2, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internNameT_extTop n h1).trans (internExprT_extTop e h2)).trans ((iX h3))

end ConLecheX86.F2.Prove.F11.BelowKeep.PinnedX

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F11.BelowKeep.QuotAtX

/-- **The walks bundle, filled** from `PinnedX`. -/
theorem walks : Walks :=
  ⟨fun _ N _ _ h => PinnedX.internNameT_extTop N h,
   fun _ u _ _ h => PinnedX.internLevelT_extTop u h,
   fun _ e _ _ h => PinnedX.internExprT_extTop e h,
   fun _ hf _ as _ _ h => PinnedX.internListT_extTop (fun hj => hf _ _ _ _ hj) as h⟩

/-- **`quotAtHF2` of the checker's cold checks extends the store**, premise-free. -/
theorem quotAtH_extTop : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
    quotAtHF2 st k cv = some (c, st') →
      ExtTop st st' :=
  quotAtH_extTop_at walks

end ConLecheX86.F2.Prove.F11.BelowKeep.QuotAtX
