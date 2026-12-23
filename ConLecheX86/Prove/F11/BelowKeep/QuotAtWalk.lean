import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.M4a.Pinned

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Prove.F11.BelowKeep.PinnedX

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

/-- **`internNameT` extends the store** (component by component). -/
theorem internNameT_extTop : ∀ (N : Name) {st st' : Store} {h : Handle},
    internNameT st N = some (h, st') → ExtTop st st'
  | .anonymous, st, st', h, hi => by
    simp only [internNameT] at hi
    exact intern_extTop hi
  | .str p s, st, st', h, hi => by
    simp only [internNameT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, sh, st₂, h2, h3⟩ := hi
    exact ((internNameT_extTop p h1).trans (intern_extTop h2)).trans (intern_extTop h3)
  | .num p k, st, st', h, hi => by
    simp only [internNameT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, h2⟩ := hi
    exact (internNameT_extTop p h1).trans (intern_extTop h2)

/-- **`internLevelT` extends the store.** -/
theorem internLevelT_extTop : ∀ (u : Level) {st st' : Store} {h : Handle},
    internLevelT st u = some (h, st') → ExtTop st st'
  | .zero, st, st', h, hi => by
    simp only [internLevelT] at hi
    exact intern_extTop hi
  | .succ u, st, st', h, hi => by
    simp only [internLevelT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internLevelT_extTop u h1).trans (intern_extTop h2)
  | .max u v, st, st', h, hi => by
    simp only [internLevelT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internLevelT_extTop u h1).trans (internLevelT_extTop v h2)).trans (intern_extTop h3)
  | .imax u v, st, st', h, hi => by
    simp only [internLevelT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internLevelT_extTop u h1).trans (internLevelT_extTop v h2)).trans (intern_extTop h3)
  | .param n, st, st', h, hi => by
    simp only [internLevelT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internNameT_extTop n h1).trans (intern_extTop h2)

/-- **The level LIST node.** -/
theorem internLsT_extTop {us : List Level} {st st' : Store} {h : Handle}
    (hi : internLsT st us = some (h, st')) : ExtTop st st' := by
  simp only [internLsT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
  obtain ⟨hs, st₁, h1, h2⟩ := hi
  exact (internListT_extTop (fun hi => internLevelT_extTop _ hi) us h1).trans (intern_extTop h2)

/-- **`internExprT` extends the store** (a tree walk, arm by arm). -/
theorem internExprT_extTop : ∀ (e : Expr) {st st' : Store} {h : Handle},
    internExprT st e = some (h, st') → ExtTop st st'
  | .bvar i, st, st', h, hi => by
    simp only [internExprT] at hi
    exact intern_extTop hi
  | .fvar i t, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internExprT_extTop t h1).trans (intern_extTop h2)
  | .sort u, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (internLevelT_extTop u h1).trans (intern_extTop h2)
  | .const n us, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internNameT_extTop n h1).trans (internLsT_extTop h2)).trans (intern_extTop h3)
  | .app f y, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internExprT_extTop f h1).trans (internExprT_extTop y h2)).trans (intern_extTop h3)
  | .lam t y, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internExprT_extTop t h1).trans (internExprT_extTop y h2)).trans (intern_extTop h3)
  | .forallE t y, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internExprT_extTop t h1).trans (internExprT_extTop y h2)).trans (intern_extTop h3)
  | .letE t y z, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, c, st₃, h3, h4⟩ := hi
    exact (((internExprT_extTop t h1).trans (internExprT_extTop y h2)).trans
      (internExprT_extTop z h3)).trans (intern_extTop h4)
  | .lit (.natVal v), st, st', h, hi => by
    simp only [internExprT] at hi
    exact intern_extTop hi
  | .lit (.strVal s), st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (intern_extTop h1).trans (intern_extTop h2)
  | .lit (.byteArrayVal s), st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    exact (intern_extTop h1).trans (intern_extTop h2)
  | .proj n i e, st, st', h, hi => by
    simp only [internExprT, ConLecheX86.Link.obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    exact ((internNameT_extTop n h1).trans (internExprT_extTop e h2)).trans (intern_extTop h3)

/-- **A list of names** (the form `internCVT` and `internCapsT` call). -/
theorem internNamesT_extTop {ns : List Name} {st st' : Store} {hs : List Handle}
    (hi : internListT internNameT st ns = some (hs, st')) : ExtTop st st' :=
  internListT_extTop (fun hi => internNameT_extTop _ hi) ns hi

/-- **A list of levels.** -/
theorem internLevelsT_extTop {us : List Level} {st st' : Store} {hs : List Handle}
    (hi : internListT internLevelT st us = some (hs, st')) : ExtTop st st' :=
  internListT_extTop (fun hi => internLevelT_extTop _ hi) us hi

/-- **A list of terms.** -/
theorem internExprsT_extTop {es : List Expr} {st st' : Store} {hs : List Handle}
    (hi : internListT internExprT st es = some (hs, st')) : ExtTop st st' :=
  internListT_extTop (fun hi => internExprT_extTop _ hi) es hi

end ConLecheX86.Prove.F11.BelowKeep.PinnedX
