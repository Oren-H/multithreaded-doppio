import ConLecheX86.Prove.F11.ExtKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.F2.Models.AliasIlp

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead

/-! ## `ExtKeep`: the walk extends the store (`ExtTop`) -/

section ExtKeep

open ConLecheX86.Prove.F11.ExtKeep

namespace ConLecheX86.Prove.F11.ExtKeep.Levels

/-- `ILPS.intern`, the walk state's intern. -/
theorem wIT {s s' : ILPS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.intern v = some (h, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold ILPS.intern at hr
  cases hi : s.st.internE v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI hi hD

/-- `ilpOut`, the arm's end: the table write keeps the store of the arm's answer. -/
theorem wOT {h : Handle} {x : Option (Handle × ILPS)} {r : Handle} {s' : ILPS} {D : Store}
    (hr : ilpOut h x = some (r, s')) (hd : ∀ r1 s1, x = some (r1, s1) → ExtTop D s1.st) :
    ExtTop D s'.st := by
  cases x with
  | none => cases hr
  | some q =>
    obtain ⟨r1, s1⟩ := q
    cases hr
    exact hd r s1 rfl

set_option hygiene false in
scoped macro "dkX_walkT" : tactic => `(tactic| (
  repeat' (first
    | (refine wOT hr ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wIT, sI, sLs, sLm, sLi, sLl])))

/-- `instLPGoT` / `instLPEnterT` extend the store (twin of `instLP_extD`). -/
theorem instLPT_extD (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoT ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPEnterT ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnterT ks us m s = some (r, s') → m < h → ExtTop D s.st →
      ExtTop D s'.st :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → ExtTop D st → ExtTop D st' :=
    fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeWMk st ks us ush = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsNodeW_extD hr hD
  have hgo : ∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoT ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st := by
    intro s r s' D hr hD
    rw [instLPGoT] at hr
    dkX_walkT
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnterT] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

/-- `instLPWT` extends the store (twin of `instLPW_ext`). -/
theorem instLPWT_ext {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPWT p st ks us e = some (r, st')) : ExtTop st st' := by
  unfold instLPWT at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact ExtTop.refl _ |
    exact (instLPT_extD ks us e).1 _ _ _ _ (by assumption) (ExtTop.refl _))

end ConLecheX86.Prove.F11.ExtKeep.Levels

end ExtKeep

/-! ## `BelowKeep`: the same two, at `BelowKeep`'s `ExtTop` -/

section BelowKeep

open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.Prove.F11.BelowKeep.Levels

/-- `ILPS.intern`, the walk state's intern. -/
theorem wIT {s s' : ILPS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.intern v = some (h, s')) (hD : ExtTop D s.st) : ExtTop D s'.st := by
  unfold ILPS.intern at hr
  cases hi : s.st.internE v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI hi hD

/-- `ilpOut`, the arm's end: the table write keeps the store of the arm's answer. -/
theorem wOT {h : Handle} {x : Option (Handle × ILPS)} {r : Handle} {s' : ILPS} {D : Store}
    (hr : ilpOut h x = some (r, s')) (hd : ∀ r1 s1, x = some (r1, s1) → ExtTop D s1.st) :
    ExtTop D s'.st := by
  cases x with
  | none => cases hr
  | some q =>
    obtain ⟨r1, s1⟩ := q
    cases hr
    exact hd r s1 rfl

set_option hygiene false in
scoped macro "dkX_walkT" : tactic => `(tactic| (
  repeat' (first
    | (refine wOT hr ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wIT, sI, sLs, sLm, sLi, sLl])))

/-- `instLPGoT` / `instLPEnterT` extend the store (twin of `instLP_extD`). -/
theorem instLPT_extD (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoT ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPEnterT ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnterT ks us m s = some (r, s') → m < h → ExtTop D s.st →
      ExtTop D s'.st :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → ExtTop D st → ExtTop D st' :=
    fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeWMk st ks us ush = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsNodeW_extD hr hD
  have hgo : ∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoT ks us h s = some (r, s') → ExtTop D s.st → ExtTop D s'.st := by
    intro s r s' D hr hD
    rw [instLPGoT] at hr
    dkX_walkT
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnterT] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

/-- `instLPWT` extends the store (twin of `instLPW_ext`). -/
theorem instLPWT_ext {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPWT p st ks us e = some (r, st')) : ExtTop st st' := by
  unfold instLPWT at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact ExtTop.refl _ |
    exact (instLPT_extD ks us e).1 _ _ _ _ (by assumption) (ExtTop.refl _))

end ConLecheX86.Prove.F11.BelowKeep.Levels

end BelowKeep

/-! ## `DeclKeepA`: the walk keeps the three numbers (`DeclFlags`) -/

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.DeclKeepA

/-- `ILPS.intern`, the walk state's intern. -/
theorem wIT {s s' : ILPS} {v : NodeE} {h : Handle} {D : Flags}
    (hr : s.intern v = some (h, s')) (hD : flags s.st = D) : flags s'.st = D := by
  unfold ILPS.intern at hr
  cases hi : s.st.internE v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI hi hD

/-- `ilpOut`, the arm's end: the table write keeps the store of the arm's answer. -/
theorem wOT {h : Handle} {x : Option (Handle × ILPS)} {r : Handle} {s' : ILPS} {D : Flags}
    (hr : ilpOut h x = some (r, s')) (hd : ∀ r1 s1, x = some (r1, s1) → flags s1.st = D) :
    flags s'.st = D := by
  cases x with
  | none => cases hr
  | some q =>
    obtain ⟨r1, s1⟩ := q
    cases hr
    exact hd r s1 rfl

set_option hygiene false in
scoped macro "dkA_walkT" : tactic => `(tactic| (
  repeat' (first
    | (refine wOT hr ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wIT, sI, sLs, sLm, sLi, sLl])))

/-- `instLPGoT` / `instLPEnterT` keep the three numbers (twin of `instLP_keepsDecl`). -/
theorem instLPT_keepsDecl (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Flags),
      instLPGoT ks us h s = some (r, s') → flags s.st = D → flags s'.st = D) ∧
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Flags),
      instLPEnterT ks us h s = some (r, s') → flags s.st = D → flags s'.st = D) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnterT ks us m s = some (r, s') → m < h → flags s.st = D →
      flags s'.st = D :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → flags st = D → flags st' = D :=
    fun hr hD => substLW_keepsDecl ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeWMk st ks us ush = some (r, st') → flags st = D →
      flags st' = D :=
    fun hr hD => substLsNodeW_keepsDecl hr hD
  have hgo : ∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Flags),
      instLPGoT ks us h s = some (r, s') → flags s.st = D → flags s'.st = D := by
    intro s r s' D hr hD
    rw [instLPGoT] at hr
    dkA_walkT
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnterT] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

/-- `instLPWT` keeps the three numbers (twin of `instLPW_keepsDecl`). -/
theorem instLPWT_keepsDecl {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPWT p st ks us e = some (r, st')) : DeclFlags st st' := by
  unfold instLPWT at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | rfl | exact (instLPT_keepsDecl ks us e).1 _ _ _ _ (by assumption) rfl)

end ConLecheX86.Prove.F11.DeclKeepA
