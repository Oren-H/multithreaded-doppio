import ConLecheX86.M4a.NatPins
import ConLecheX86.Prove.F11.EnvKeepRead

open Kraken.X64

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot

namespace ConLecheX86.Prove.F9.ColdKeep

/-- A term node's intern keeps the three numbers. -/
theorem internE_flags {st st' : Store} {v : NodeE} {h : Handle} (hi : st.internE v = some (h, st')) :
    DeclFlags st st' := intern_flags hi

/-- A level node's intern keeps them. -/
theorem internL_flags {st st' : Store} {v : NodeL} {h : Handle} (hi : st.internL v = some (h, st')) :
    DeclFlags st st' := intern_flags hi

/-- A name node's intern keeps them. -/
theorem internN_flags {st st' : Store} {v : NodeN} {h : Handle} (hi : st.internN v = some (h, st')) :
    DeclFlags st st' := intern_flags hi

/-- A string's intern keeps them. -/
theorem internS_flags {st st' : Store} {x : String} {h : Handle} (hi : st.internS x = some (h, st')) :
    DeclFlags st st' := intern_flags hi

/-- A byte string's intern keeps them. -/
theorem internB_flags {st st' : Store} {b : ByteArray} {h : Handle} (hi : st.internB b = some (h, st')) :
    DeclFlags st st' := intern_flags hi

/-- A level list's intern keeps them. -/
theorem internLs_flags {st st' : Store} {us : List Handle} {h : Handle}
    (hi : st.internLs us = some (h, st')) : DeclFlags st st' := intern_flags hi

/-- **`internNameT` keeps them** (component by component). -/
theorem internNameT_flags : ∀ (N : Name) {st st' : Store} {h : Handle},
    NatPins.internNameT N st = some (h, st') → DeclFlags st st'
  | .anonymous, _, _, _, hi => by
    simp only [NatPins.internNameT] at hi
    exact internN_flags hi
  | .str p _, _, _, _, hi => by
    simp only [NatPins.internNameT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ => exact (internNameT_flags p hi₁).trans' ((internS_flags hi₂).trans' (internN_flags hi))
      · exact nomatch hi
    · exact nomatch hi
  | .num p _, _, _, _, hi => by
    simp only [NatPins.internNameT] at hi
    split at hi
    · next hi₁ => exact (internNameT_flags p hi₁).trans' (internN_flags hi)
    · exact nomatch hi

/-- **A list of names.** -/
theorem internNamesT_flags : ∀ (Ns : List Name) {st st' : Store} {hs : List Handle},
    NatPins.internNamesT Ns st = some (hs, st') → DeclFlags st st'
  | [], _, _, _, hi => by
    simp only [NatPins.internNamesT, Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2]
  | N :: Ns, _, _, _, hi => by
    simp only [NatPins.internNamesT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2]
        exact (internNameT_flags N hi₁).trans' (internNamesT_flags Ns hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **`internLevelT` keeps them.** -/
theorem internLevelT_flags : ∀ (u : Level) {st st' : Store} {h : Handle},
    NatPins.internLevelT u st = some (h, st') → DeclFlags st st'
  | .zero, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    exact internL_flags hi
  | .succ u, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ => exact (internLevelT_flags u hi₁).trans' (internL_flags hi)
    · exact nomatch hi
  | .max u v, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        exact (internLevelT_flags u hi₁).trans' ((internLevelT_flags v hi₂).trans' (internL_flags hi))
      · exact nomatch hi
    · exact nomatch hi
  | .imax u v, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        exact (internLevelT_flags u hi₁).trans' ((internLevelT_flags v hi₂).trans' (internL_flags hi))
      · exact nomatch hi
    · exact nomatch hi
  | .param n, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ => exact (internNameT_flags n hi₁).trans' (internL_flags hi)
    · exact nomatch hi

/-- **A list of levels.** -/
theorem internLevelsT_flags : ∀ (us : List Level) {st st' : Store} {hs : List Handle},
    NatPins.internLevelsT us st = some (hs, st') → DeclFlags st st'
  | [], _, _, _, hi => by
    simp only [NatPins.internLevelsT, Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2]
  | u :: us, _, _, _, hi => by
    simp only [NatPins.internLevelsT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2]
        exact (internLevelT_flags u hi₁).trans' (internLevelsT_flags us hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **The level LIST node.** -/
theorem internLsT_flags {us : List Level} {st st' : Store} {h : Handle}
    (hi : NatPins.internLsT us st = some (h, st')) : DeclFlags st st' := by
  simp only [NatPins.internLsT] at hi
  split at hi
  · next hi₁ => exact (internLevelsT_flags us hi₁).trans' (internLs_flags hi)
  · exact nomatch hi

/-- **The term intern, with its memo.** The memo is threaded but never read into the store, so the statement
quantifies over both memos and says nothing about them. -/
theorem internExprGo_flags : ∀ (e : Expr) {st st' : Store} {m m' : NatPins.EMemo} {h : Handle},
    NatPins.internExprGo e st m = some (h, st', m') → DeclFlags st st'
  | .bvar _, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [← hi.2.1]
      exact internE_flags hi₁
    · exact nomatch hi
  | .fvar _ ty, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internExprGo_flags ty hi₁).trans' (internE_flags hi₂)
      · exact nomatch hi
    · exact nomatch hi
  | .sort u, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internLevelT_flags u hi₁).trans' (internE_flags hi₂)
      · exact nomatch hi
    · exact nomatch hi
  | .const n us, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        split at hi
        · next hi₃ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          rw [← hi.2.1]
          exact (internNameT_flags n hi₁).trans'
            ((internLsT_flags hi₂).trans' (internE_flags hi₃))
        · exact nomatch hi
      · exact nomatch hi
    · exact nomatch hi
  | .lit (.natVal _), _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [← hi.2.1]
      exact internE_flags hi₁
    · exact nomatch hi
  | .lit (.strVal _), _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internS_flags hi₁).trans' (internE_flags hi₂)
      · exact nomatch hi
    · exact nomatch hi
  | .lit (.byteArrayVal _), _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internB_flags hi₁).trans' (internE_flags hi₂)
      · exact nomatch hi
    · exact nomatch hi
  | .app f a, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [hi.2.1]
    · split at hi
      · next hi₁ =>
        split at hi
        · next hi₂ =>
          split at hi
          · next hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            rw [← hi.2.1]
            exact (internExprGo_flags f hi₁).trans'
              ((internExprGo_flags a hi₂).trans' (internE_flags hi₃))
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .lam ty b, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [hi.2.1]
    · split at hi
      · next hi₁ =>
        split at hi
        · next hi₂ =>
          split at hi
          · next hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            rw [← hi.2.1]
            exact (internExprGo_flags ty hi₁).trans'
              ((internExprGo_flags b hi₂).trans' (internE_flags hi₃))
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .forallE ty b, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [hi.2.1]
    · split at hi
      · next hi₁ =>
        split at hi
        · next hi₂ =>
          split at hi
          · next hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            rw [← hi.2.1]
            exact (internExprGo_flags ty hi₁).trans'
              ((internExprGo_flags b hi₂).trans' (internE_flags hi₃))
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .letE ty v b, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [hi.2.1]
    · split at hi
      · next hi₁ =>
        split at hi
        · next hi₂ =>
          split at hi
          · next hi₃ =>
            split at hi
            · next hi₄ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              rw [← hi.2.1]
              exact (internExprGo_flags ty hi₁).trans'
                ((internExprGo_flags v hi₂).trans'
                  ((internExprGo_flags b hi₃).trans' (internE_flags hi₄)))
            · exact nomatch hi
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .proj sn _ x, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [hi.2.1]
    · split at hi
      · next hi₁ =>
        split at hi
        · next hi₂ =>
          split at hi
          · next hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            rw [← hi.2.1]
            exact (internNameT_flags sn hi₁).trans'
              ((internExprGo_flags x hi₂).trans' (internE_flags hi₃))
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi

/-- **The term intern** (a fresh memo). -/
theorem internExprT_flags {e : Expr} {st st' : Store} {h : Handle}
    (hi : NatPins.internExprT e st = some (h, st')) : DeclFlags st st' := by
  simp only [NatPins.internExprT] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact internExprGo_flags e hi₁
  · exact nomatch hi

/-- **A list of terms, one memo threaded through.** -/
theorem internExprsGo_flags : ∀ (es : List Expr) {st st' : Store} {m m' : NatPins.EMemo}
    {hs : List Handle}, NatPins.internExprsGo es st m = some (hs, st', m') → DeclFlags st st'
  | [], _, _, _, _, _, hi => by
    simp only [NatPins.internExprsGo, Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2.1]
  | e :: es, _, _, _, _, _, hi => by
    simp only [NatPins.internExprsGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internExprGo_flags e hi₁).trans' (internExprsGo_flags es hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **A list of terms** (a fresh memo). -/
theorem internExprsT_flags {es : List Expr} {st st' : Store} {hs : List Handle}
    (hi : NatPins.internExprsT es st = some (hs, st')) : DeclFlags st st' := by
  simp only [NatPins.internExprsT] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact internExprsGo_flags es hi₁
  · exact nomatch hi

/-- **`substConst0H` keeps them** — the walk on the application spine. Its recursion is on the handle
(`termination_by e`), so the induction is the strong one on `Nat`, as `substConst0H_spec` does. -/
theorem substConst0H_flags {n r : Handle} : ∀ (e : Handle) {st st' : Store} {e' : Handle},
    NatPins.substConst0H n r st e = some (e', st') → DeclFlags st st' := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro st st' e' hi
  rw [NatPins.substConst0H] at hi
  split at hi
  · next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2]
  · next f a _ =>
    split at hi
    · next hf =>
      split at hi
      · next ha =>
        split at hi
        · next hi₁ =>
          split at hi
          · next hi₂ =>
            split at hi
            · next =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              rw [← hi.2]
              exact (ih f hf hi₁).trans' (ih a ha hi₂)
            · next =>
              exact ((ih f hf hi₁).trans' (ih a ha hi₂)).trans' (internE_flags hi)
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
    · exact nomatch hi
  · next s i x _ =>
    split at hi
    · next hx =>
      split at hi
      · next hi₁ =>
        split at hi
        · next =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          rw [← hi.2]
          exact ih x hx hi₁
        · next => exact (ih x hx hi₁).trans' (internE_flags hi)
      · exact nomatch hi
    · exact nomatch hi
  · next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2]

/-- **A list, by `substConst0H`.** -/
theorem substConst0ListH_flags {n r : Handle} : ∀ (es : List Handle) {st st' : Store}
    {es' : List Handle}, NatPins.substConst0ListH n r es st = some (es', st') → DeclFlags st st'
  | [], _, _, _, hi => by
    simp only [NatPins.substConst0ListH, Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2]
  | e :: es, _, _, _, hi => by
    simp only [NatPins.substConst0ListH] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2]
        exact (substConst0H_flags e hi₁).trans' (substConst0ListH_flags es hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- The three numbers, as a value. -/
abbrev Flags := Std.HashMap Handle Nat × Bool × Bool × Bool

/-- The three numbers of a store. -/
abbrev flags (st : Store) : Flags := (st.decl, st.natRes, st.strRes)

theorem fE {st st' : Store} {v : NodeE} {h : Handle} {D : Flags}
    (hi : st.internE v = some (h, st')) (hD : flags st = D) : flags st' = D :=
  (internE_flags hi).trans hD

theorem fApp {st st' : Store} {f a h : Handle} {D : Flags}
    (hi : st.mkApp f a = some (h, st')) (hD : flags st = D) : flags st' = D := fE hi hD

theorem fLam {st st' : Store} {ty b h : Handle} {D : Flags}
    (hi : st.mkLam ty b = some (h, st')) (hD : flags st = D) : flags st' = D := fE hi hD

theorem fForallE {st st' : Store} {ty b h : Handle} {D : Flags}
    (hi : st.mkForallE ty b = some (h, st')) (hD : flags st = D) : flags st' = D := fE hi hD

theorem fLetE {st st' : Store} {ty v b h : Handle} {D : Flags}
    (hi : st.mkLetE ty v b = some (h, st')) (hD : flags st = D) : flags st' = D := fE hi hD

theorem fProj {st st' : Store} {sn : Handle} {i : Nat} {e h : Handle} {D : Flags}
    (hi : st.mkProj sn i e = some (h, st')) (hD : flags st = D) : flags st' = D := fE hi hD

/-- **`substConstAllGo` keeps them** — the walk under binders, memoised by handle. Its recursion is on the
handle too, and the memo is threaded without being read into the store. -/
theorem substConstAllGo_fl {n r : Handle} : ∀ (e : Handle) {st st' : Store} {m m' : NatPins.HMemo}
    {e' : Handle} {D : Flags}, NatPins.substConstAllGo n r st m e = some (e', st', m') →
    flags st = D → flags st' = D := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  have ih' : ∀ {st₀ st₁ : Store} {mm mm' : NatPins.HMemo} {x y : Handle} {D : Flags},
      NatPins.substConstAllGo n r st₀ mm x = some (y, st₁, mm') → x < e → flags st₀ = D →
      flags st₁ = D := fun hr hlt hD => ih _ hlt hr hD
  intro st st' m m' e' D hi hD
  rw [NatPins.substConstAllGo] at hi
  repeat' split at hi
  all_goals (try cases hi)
  all_goals solve_by_elim (maxDepth := 20) only [*, fE, fApp, fLam, fForallE, fLetE, fProj, ih']

theorem substConstAllGo_flags {n r : Handle} (e : Handle) {st st' : Store} {m m' : NatPins.HMemo}
    {e' : Handle} (hi : NatPins.substConstAllGo n r st m e = some (e', st', m')) :
    DeclFlags st st' := substConstAllGo_fl e hi rfl

/-- **The walk under binders** (a fresh memo). -/
theorem substConstAllH_flags {n r e : Handle} {st st' : Store} {e' : Handle}
    (hi : NatPins.substConstAllH n r e st = some (e', st')) : DeclFlags st st' := by
  simp only [NatPins.substConstAllH] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact substConstAllGo_flags e hi₁
  · exact nomatch hi

/-- **A list, by the walk under binders, one memo threaded through.** -/
theorem substConstAllListGo_flags {n r : Handle} : ∀ (es : List Handle) {st st' : Store}
    {m m' : NatPins.HMemo} {es' : List Handle},
    NatPins.substConstAllListGo n r es st m = some (es', st', m') → DeclFlags st st'
  | [], _, _, _, _, _, hi => by
    simp only [NatPins.substConstAllListGo, Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2.1]
  | e :: es, _, _, _, _, _, hi => by
    simp only [NatPins.substConstAllListGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (substConstAllGo_flags e hi₁).trans' (substConstAllListGo_flags es hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **A list, by the walk under binders** (a fresh memo). -/
theorem substConstAllListH_flags {n r : Handle} {es : List Handle} {st st' : Store} {es' : List Handle}
    (hi : NatPins.substConstAllListH n r es st = some (es', st')) : DeclFlags st st' := by
  simp only [NatPins.substConstAllListH] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact substConstAllListGo_flags es hi₁
  · exact nomatch hi

/-- **A builder that answers keeps the three numbers.** -/
abbrev SKeeps {α : Type} (c : Pins.SB α) : Prop :=
  ∀ (st : Store) (a : α) (st' : Store), c st = some (a, st') → DeclFlags st st'

theorem skeeps_pure {α : Type} (a : α) : SKeeps (pure a : Pins.SB α) := by
  intro st b st' h
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  rw [h.2]

theorem skeeps_bind {α β : Type} {c : Pins.SB α} {f : α → Pins.SB β} (hc : SKeeps c)
    (hf : ∀ a, SKeeps (f a)) : SKeeps (c >>= f) := by
  intro st b st' h
  simp only [bind, StateT.bind] at h
  cases hcs : c st with
  | none => rw [hcs] at h; exact nomatch h
  | some p =>
    obtain ⟨a, st₁⟩ := p
    rw [hcs] at h
    exact (hc st a st₁ hcs).trans' (hf a st₁ b st' h)

/-- A store walk lifted into the builder. -/
theorem skeeps_lift {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ {st : Store} {a : α} {st' : Store}, f st = some (a, st') → DeclFlags st st') :
    SKeeps (Pins.lift f) := fun _ _ _ h => hf h

/-- `need` either answers at once or gives up. -/
theorem skeeps_need {α : Type} (o : Option α) : SKeeps (Pins.need o) := by
  intro st a st' h
  simp only [Pins.need] at h
  split at h
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]
  · exact nomatch h

theorem skeeps_mapM {α β : Type} {f : α → Pins.SB β} (hf : ∀ a, SKeeps (f a)) :
    ∀ (l : List α), SKeeps (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact skeeps_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact skeeps_bind (hf a) (fun _ => skeeps_bind (skeeps_mapM hf l) (fun _ => skeeps_pure _))

/-- One step of a `do` of the `Option` monad. -/
theorem opt_bind_ok {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl, h⟩

/-- **M1's own name encoder keeps them**, the one the type pins use. -/
theorem encodeN_flags : ∀ (N : Name) {st st' : Store} {h : Handle},
    st.encodeN N = some (h, st') → DeclFlags st st'
  | .anonymous, _, _, _, hi => by
    simp only [Store.encodeN] at hi
    exact internN_flags hi
  | .str p _, _, _, _, hi => by
    simp only [Store.encodeN, Option.bind_eq_bind] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_ok hi
    obtain ⟨hp, st1⟩ := q1
    obtain ⟨q2, h2, hi⟩ := opt_bind_ok hi
    obtain ⟨hx, st2⟩ := q2
    exact (encodeN_flags p h1).trans' ((internS_flags h2).trans' (internN_flags hi))
  | .num p _, _, _, _, hi => by
    simp only [Store.encodeN, Option.bind_eq_bind] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_ok hi
    obtain ⟨hp, st1⟩ := q1
    exact (encodeN_flags p h1).trans' (internN_flags hi)

/-- **One written entry interned.** -/
theorem entH_skeeps (anonH lzH : Handle) (tab : Array Pins.HVal) (en : Pins.PEnt) :
    SKeeps (Pins.entH anonH lzH tab en) := by
  have hN : ∀ v : NodeN, SKeeps (Pins.lift (fun st => st.internN v)) :=
    fun _ => skeeps_lift internN_flags
  have hL : ∀ v : NodeL, SKeeps (Pins.lift (fun st => st.internL v)) :=
    fun _ => skeeps_lift internL_flags
  have hE : ∀ v : NodeE, SKeeps (Pins.lift (fun st => st.internE v)) :=
    fun _ => skeeps_lift internE_flags
  have hS : ∀ x : String, SKeeps (Pins.lift (fun st => st.internS x)) :=
    fun _ => skeeps_lift internS_flags
  have hLs : ∀ us : List Handle, SKeeps (Pins.lift (fun st => st.internLs us)) :=
    fun _ => skeeps_lift internLs_flags
  cases en with
  | ns _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hS _) (fun _ =>
      skeeps_bind (hN _) (fun _ => skeeps_pure _)))
  | nn _ _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hN _) (fun _ => skeeps_pure _))
  | ls _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hL _) (fun _ => skeeps_pure _))
  | lM _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hL _) (fun _ => skeeps_pure _)))
  | lI _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hL _) (fun _ => skeeps_pure _)))
  | lp _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hL _) (fun _ => skeeps_pure _))
  | b _ => exact skeeps_bind (hE _) (fun _ => skeeps_pure _)
  | f _ _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))
  | s _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))
  | c _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hLs _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))))
  | a _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))
  | lam _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))
  | fa _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))
  | le _ _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))))
  | ln _ => exact skeeps_bind (hE _) (fun _ => skeeps_pure _)
  | lstr _ => exact skeeps_bind (hS _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))
  | p _ _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))

/-- **The table of a blob's handles.** -/
theorem tabH_skeeps (anonH lzH : Handle) : ∀ (tab : Array Pins.HVal) (es : List Pins.PEnt),
    SKeeps (Pins.tabH anonH lzH tab es)
  | _, [] => by simp only [Pins.tabH]; exact skeeps_pure _
  | tab, en :: es => by
    simp only [Pins.tabH]
    exact skeeps_bind (entH_skeeps anonH lzH tab en) (fun v => tabH_skeeps anonH lzH _ es)

/-- **A blob interned.** -/
theorem blobH_skeeps (anonH lzH : Handle) (bl : Pins.PBlob) : SKeeps (Pins.blobH anonH lzH bl) :=
  skeeps_bind (tabH_skeeps anonH lzH _ bl.ents) (fun _ => skeeps_need _)

/-- **A type pin's name interned.** -/
theorem nameH_skeeps (n : Name) : SKeeps (Pins.nameH n) := skeeps_lift (encodeN_flags n)

/-- **One operation object interned.** -/
theorem opH_skeeps (anonH lzH : Handle) (o : Pins.POp) : SKeeps (Pins.opH anonH lzH o) := by
  simp only [Pins.opH]
  refine skeeps_bind (skeeps_need _) (fun _ => ?_)
  refine skeeps_bind (blobH_skeeps anonH lzH o.pin) (fun _ => ?_)
  refine skeeps_bind (skeeps_mapM (fun b => blobH_skeeps anonH lzH b) o.proofs) (fun _ => ?_)
  refine skeeps_bind (skeeps_mapM (fun p => ?_) o.typePins) (fun _ => skeeps_pure _)
  exact skeeps_bind (skeeps_need _) (fun n =>
    skeeps_bind (nameH_skeeps n) (fun _ =>
      skeeps_bind (blobH_skeeps anonH lzH p.2) (fun _ => skeeps_pure _)))

/-- **One variant interned.** -/
theorem setH_skeeps (anonH lzH : Handle) (d : Pins.PDump) : SKeeps (Pins.setH anonH lzH d) := by
  simp only [Pins.setH]
  refine skeeps_bind (skeeps_lift internS_flags) (fun _ => ?_)
  refine skeeps_bind (skeeps_mapM (fun o => opH_skeeps anonH lzH o) d.ops) (fun _ => ?_)
  exact skeeps_bind (skeeps_need _) (fun _ => skeeps_pure _)

/-- **`pn_variant` keeps them**: a variant already parsed is a read; a fresh one is the parse and
`setH`'s interns. -/
theorem pnVariant_flags {anonH lzH : Handle} {k : Nat} {st st' : Store} {ps ps' : Pins.PinSt}
    {r : Option Pins.PinSetH} (h : Pins.pnVariant anonH lzH k st ps = .ok (r, st', ps')) :
    DeclFlags st st' := by
  simp only [Pins.pnVariant] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals (first
    | exact DeclFlags.refl' _
    | exact setH_skeeps _ _ _ _ _ _ ‹_›)

section Core

variable (C : CoreI)

/-- **A run of a working-model function keeps the three numbers of the core's store.** -/
abbrev CKeep {α : Type} (c : WM C.CS α) : Prop :=
  Keeps (fun s s' : C.CS => DeclFlags (C.store s) (C.store s')) c

/-- **A run hands the state back untouched** — the readers and the guards. -/
abbrev CSame {α : Type} (c : WM C.CS α) : Prop := Keeps (fun s s' : C.CS => s' = s) c

variable {C}

theorem ckeep_of_csame {α : Type} {c : WM C.CS α} (h : CSame C c) : CKeep C c :=
  keeps_mono (fun _ _ he => by rw [he]) h

/-- **The declaration map alone**, out of the three numbers. `CKeep` keeps the TRIPLE
(`decl, natRes, strRes`) because that is what the walks of `NatPins` hand back in one equation; a caller
that asks only for the declaration map crosses to it here, and not by
`kdC_of_kDeclKeep`, which is stated over `RM`. -/
theorem ckeepDecl_of_ckeep {α : Type} {c : WM C.CS α} (h : CKeep C c) :
    Keeps (fun s s' : C.CS => (C.store s').decl = (C.store s).decl) c :=
  keeps_mono (fun _ _ hd => (DeclFlags.parts hd).1) h

theorem csame_pure {α : Type} (a : α) : CSame C (pure a) :=
  keeps_pure (fun s s' : C.CS => s' = s) (fun _ => rfl) a

theorem csame_bind {α β : Type} {c : WM C.CS α} {f : α → WM C.CS β} (hc : CSame C c)
    (hf : ∀ a, CSame C (f a)) : CSame C (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

theorem ckeep_pure {α : Type} (a : α) : CKeep C (pure a) :=
  keeps_pure (fun s s' : C.CS => DeclFlags (C.store s) (C.store s')) (fun _ => rfl) a

theorem ckeep_bind {α β : Type} {c : WM C.CS α} {f : α → WM C.CS β} (hc : CKeep C c)
    (hf : ∀ a, CKeep C (f a)) : CKeep C (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

/-- A give-up never answers, so it keeps everything. -/
theorem ckeep_exitW {α : Type} (x : Exit) : CKeep C (NatPins.exitW (σ := C.CS) (α := α) x) := by
  intro s s' a h
  exact nomatch h

theorem csame_exitW {α : Type} (x : Exit) : CSame C (NatPins.exitW (σ := C.CS) (α := α) x) := by
  intro s s' a h
  exact nomatch h

/-- **A store walk run inside the core's state keeps what the walk keeps.** -/
theorem ckeep_liftStore (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
    {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ {st : Store} {a : α} {st' : Store}, f st = some (a, st') → DeclFlags st st') :
    CKeep C (C.liftStore f) := by
  intro s s' a h
  simp only [CoreI.liftStore] at h
  split at h
  · next a₁ st₁ hf₁ =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, hsw]
    exact hf hf₁
  · exact nomatch h

/-- **What these arms need of the core**: the store `withStore` put there is the one read back, and the two
entry points the arms call (`infer` and `defeq`; no arm here calls `whnf`, `ensureSort`, `isEquivL` or
`leqL`) keep the three numbers. At the checker's core both are discharged with no hypothesis. -/
structure CoreKeep (C : CoreI) : Prop where
  store_with : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st
  infer : ∀ V d h, CKeep C (C.infer V d h)
  defeq : ∀ V d a b, CKeep C (C.defeq V d a b)

/-! ## 3. The readers and the guards -/

theorem csame_getSt : CSame C (NatPins.getSt C) := by
  intro s s' a h
  simp only [NatPins.getSt, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem csame_nameOf (h : Handle) : CSame C (NatPins.nameOf C h) := by
  intro s s' a hr
  simp only [NatPins.nameOf] at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
  · exact nomatch hr

theorem csame_namesOf (hs : List Handle) : CSame C (NatPins.namesOf C hs) := by
  intro s s' a hr
  simp only [NatPins.namesOf] at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
  · exact nomatch hr

theorem csame_findHd (V : EnvV) (c : Handle) : CSame C (NatPins.findHd C V c) :=
  csame_bind csame_getSt (fun _ => csame_pure _)

theorem csame_constsResolveH (V : EnvV) (fl : Bool × Bool × Bool) (e : Handle) :
    CSame C (NatPins.constsResolveH C V fl e) := by
  intro s s' a hr
  simp only [NatPins.constsResolveH] at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
  · exact nomatch hr

theorem csame_closed0H (e : Handle) : CSame C (NatPins.closed0H C e) := by
  intro s s' a hr
  simp only [NatPins.closed0H] at hr
  split at hr
  · exact nomatch hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm

theorem csame_noFvarH (e : Handle) : CSame C (NatPins.noFvarH C e) := by
  intro s s' a h
  simp only [NatPins.noFvarH, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- The four syntactic guards of a pinned term read the store and nothing else. -/
theorem csame_termGuardH (V : EnvV) (fl : Bool × Bool × Bool) (e : Handle) :
    CSame C (NatPins.termGuardH C V fl e) := by
  refine csame_bind (csame_closed0H e) (fun b1 => ?_)
  split
  · refine csame_bind (csame_noFvarH e) (fun b2 => ?_)
    split
    · refine csame_bind csame_getSt (fun st => ?_)
      split
      · exact csame_constsResolveH V fl e
      · exact csame_pure _
    · exact csame_pure _
  · exact csame_pure _

variable (hC : CoreKeep C)
include hC

theorem ckeep_nameH (N : Name) : CKeep C (NatPins.nameH C N) :=
  ckeep_liftStore hC.store_with (internNameT_flags N)

theorem ckeep_exprH (e : Expr) : CKeep C (NatPins.exprH C e) :=
  ckeep_liftStore hC.store_with internExprT_flags

theorem ckeep_findN (V : EnvV) (N : Name) : CKeep C (NatPins.findN C V N) :=
  ckeep_bind (ckeep_nameH hC N) (fun _ =>
    ckeep_bind (ckeep_of_csame csame_getSt) (fun _ => ckeep_pure _))

theorem ckeep_isExpr (h : Handle) (T : Expr) : CKeep C (NatPins.isExpr C h T) :=
  ckeep_bind (ckeep_exprH hC T) (fun _ => ckeep_pure _)

theorem ckeep_matchesPinH (cv : CValH) (pin : ConstantVal) : CKeep C (NatPins.matchesPinH C cv pin) := by
  refine ckeep_bind (ckeep_of_csame (csame_nameOf cv.name)) (fun n => ?_)
  split
  · refine ckeep_bind (ckeep_of_csame (csame_namesOf cv.lps)) (fun lps => ?_)
    split
    · exact ckeep_isExpr hC _ _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_natIndOkH (o : Option CInfoH) : CKeep C (NatPins.natIndOkH C o) := by
  simp only [NatPins.natIndOkH]
  split
  · split
    · exact ckeep_isExpr hC _ _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_natZeroOkH (o : Option CInfoH) : CKeep C (NatPins.natZeroOkH C o) := by
  simp only [NatPins.natZeroOkH]
  split
  · split
    · exact ckeep_isExpr hC _ _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_natSuccOkH (o : Option CInfoH) : CKeep C (NatPins.natSuccOkH C o) := by
  simp only [NatPins.natSuccOkH]
  split
  · split
    · exact ckeep_isExpr hC _ _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_natLitSupportedH (V : EnvV) : CKeep C (NatPins.natLitSupportedH C V) := by
  refine ckeep_bind (ckeep_findN hC V _) (fun o1 => ckeep_bind (ckeep_natIndOkH hC o1) (fun b1 => ?_))
  split
  · refine ckeep_bind (ckeep_findN hC V _) (fun o2 => ckeep_bind (ckeep_natZeroOkH hC o2) (fun b2 => ?_))
    split
    · exact ckeep_bind (ckeep_findN hC V _) (fun o3 => ckeep_natSuccOkH hC o3)
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_allFoundH (V : EnvV) : ∀ (ns : List Name), CKeep C (NatPins.allFoundH C V ns)
  | [] => by simp only [NatPins.allFoundH]; exact ckeep_pure _
  | n :: ns => by
    simp only [NatPins.allFoundH]
    refine ckeep_bind (ckeep_findN hC V n) (fun o => ?_)
    split
    · exact ckeep_allFoundH V ns
    · exact ckeep_pure _

theorem ckeep_litFlagsH (V : EnvV) : CKeep C (NatPins.litFlagsH C V) :=
  ckeep_bind (ckeep_allFoundH hC V _) (fun _ =>
    ckeep_bind (ckeep_allFoundH hC V _) (fun _ =>
      ckeep_bind (ckeep_allFoundH hC V _) (fun _ => ckeep_pure _)))

theorem ckeep_boolCtorOkH (V : EnvV) (n : Name) : CKeep C (NatPins.boolCtorOkH C V n) := by
  refine ckeep_bind (ckeep_findN hC V n) (fun o => ?_)
  split
  · split
    · exact ckeep_isExpr hC _ _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_natOpGuardH (V : EnvV) (N : Name) : CKeep C (NatPins.natOpGuardH C V N) := by
  refine ckeep_bind (ckeep_natLitSupportedH hC V) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_allFoundH hC V _) (fun b2 => ?_)
    split
    · split
      · refine ckeep_bind (ckeep_boolCtorOkH hC V _) (fun b3 => ?_)
        split
        · exact ckeep_boolCtorOkH hC V _
        · exact ckeep_pure _
      · exact ckeep_pure _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_natOpCodH (V : EnvV) (N : Name) (e : Handle) : CKeep C (NatPins.natOpCodH C V N e) := by
  simp only [NatPins.natOpCodH]
  split
  · refine ckeep_bind (ckeep_isExpr hC _ _) (fun b1 => ?_)
    split
    · refine ckeep_bind (ckeep_findN hC V _) (fun o => ?_)
      split
      · split
        · exact ckeep_isExpr hC _ _
        · exact ckeep_pure _
      · exact ckeep_pure _
    · exact ckeep_pure _
  · exact ckeep_isExpr hC _ _

theorem ckeep_natOpTyPinnedH (V : EnvV) (N : Name) (ty : Handle) :
    CKeep C (NatPins.natOpTyPinnedH C V N ty) := by
  simp only [NatPins.natOpTyPinnedH]
  refine ckeep_bind (ckeep_of_csame csame_getSt) (fun st => ?_)
  split
  · split
    · refine ckeep_bind (ckeep_isExpr hC _ _) (fun b1 => ?_)
      split
      · exact ckeep_natOpCodH hC V N _
      · exact ckeep_pure _
    · exact ckeep_pure _
  · split
    · split
      · refine ckeep_bind (ckeep_isExpr hC _ _) (fun b1 => ?_)
        split
        · refine ckeep_bind (ckeep_isExpr hC _ _) (fun b2 => ?_)
          split
          · exact ckeep_natOpCodH hC V N _
          · exact ckeep_pure _
        · exact ckeep_pure _
      · exact ckeep_pure _
    · exact ckeep_pure _

theorem ckeep_natOpStoredOkH (V : EnvV) (N : Name) (c : Handle) :
    CKeep C (NatPins.natOpStoredOkH C V N c) := by
  refine ckeep_bind (ckeep_of_csame (csame_findHd V c)) (fun o => ?_)
  split
  · split
    · exact ckeep_natOpTyPinnedH hC V N _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_certifyNatEqsH (V : EnvV) : ∀ (eqs : List (Handle × Handle)),
    CKeep C (NatPins.certifyNatEqsH C V eqs)
  | [] => by simp only [NatPins.certifyNatEqsH]; exact ckeep_pure _
  | (a, b) :: rest => by
    simp only [NatPins.certifyNatEqsH]
    refine ckeep_bind (hC.defeq V 2 a b) (fun ok => ?_)
    split
    · exact ckeep_certifyNatEqsH V rest
    · exact ckeep_pure _

theorem ckeep_natEqsH (N : Name) (c value' : Handle) : CKeep C (NatPins.natEqsH C N c value') := by
  simp only [NatPins.natEqsH]
  generalize natOpEquations 0 N = eqs
  induction eqs with
  | nil => simp only [NatPins.natEqsH.go]; exact ckeep_pure _
  | cons eq rest ih =>
    simp only [NatPins.natEqsH.go]
    refine ckeep_bind (ckeep_exprH hC _) (fun a => ?_)
    refine ckeep_bind (ckeep_exprH hC _) (fun b => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with (substConst0H_flags _)) (fun a' => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with (substConst0H_flags _)) (fun b' => ?_)
    exact ckeep_bind ih (fun _ => ckeep_pure _)

/-- **The structural-`Nat` block of the definition arm declares nothing.** -/
theorem ckeep_natOpArmH (V : EnvV) (ci : CInfoH) (c : Handle) :
    CKeep C (NatPins.natOpArmH C V ci c) := by
  refine ckeep_bind (ckeep_of_csame (csame_nameOf c)) (fun N => ?_)
  refine ckeep_bind (ckeep_natOpGuardH hC _ N) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_natOpStoredOkH hC _ N c) (fun b2 => ?_)
    split
    · refine ckeep_bind (ckeep_of_csame (csame_findHd _ c)) (fun o => ?_)
      split
      · refine ckeep_bind (ckeep_natEqsH hC N c _) (fun eqs => ?_)
        refine ckeep_bind (ckeep_certifyNatEqsH hC V eqs) (fun b3 => ?_)
        split
        · exact ckeep_pure _
        · exact ckeep_exitW _
      · exact ckeep_exitW _
    · exact ckeep_exitW _
  · exact ckeep_exitW _

theorem ckeep_reduceStoredOkH (V₂ : EnvV) (N : Name) (c : Handle) :
    CKeep C (NatPins.reduceStoredOkH C V₂ N c) := by
  refine ckeep_bind (ckeep_of_csame (csame_findHd V₂ c)) (fun o => ?_)
  split
  · exact ckeep_matchesPinH hC _ _
  · exact ckeep_pure _

theorem ckeep_reduceElemOkH (V : EnvV) (N : Name) : CKeep C (NatPins.reduceElemOkH C V N) := by
  simp only [NatPins.reduceElemOkH]
  split
  · refine ckeep_bind (ckeep_findN hC V _) (fun o => ?_)
    split
    · exact ckeep_matchesPinH hC _ _
    · exact ckeep_pure _
  · refine ckeep_bind (ckeep_findN hC V _) (fun o => ?_)
    split
    · exact ckeep_matchesPinH hC _ _
    · exact ckeep_pure _

/-- **The compiler-trust pin declares nothing.** -/
theorem ckeep_checkReducePinH (V : EnvV) (ci : CInfoH) (c value : Handle) :
    CKeep C (NatPins.checkReducePinH C V ci c value) := by
  refine ckeep_bind (ckeep_of_csame (csame_nameOf c)) (fun N => ?_)
  refine ckeep_bind (ckeep_reduceStoredOkH hC _ N c) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_reduceElemOkH hC V N) (fun b2 => ?_)
    split
    · refine ckeep_bind (ckeep_litFlagsH hC V) (fun fl => ?_)
      refine ckeep_bind (ckeep_exprH hC _) (fun pin => ?_)
      refine ckeep_bind (ckeep_of_csame (csame_termGuardH V fl pin)) (fun b3 => ?_)
      split
      · refine ckeep_bind (hC.defeq V 0 value pin) (fun b4 => ?_)
        split
        · refine ckeep_bind (ckeep_exprH hC _) (fun xv => ?_)
          refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun vx => ?_)
          refine ckeep_bind (hC.defeq V 1 vx xv) (fun b5 => ?_)
          split
          · exact ckeep_pure _
          · exact ckeep_exitW _
        · exact ckeep_exitW _
      · exact ckeep_exitW _
    · exact ckeep_exitW _
  · exact ckeep_exitW _

/-- The guard both divMod arms run on a name at the overlay view. -/
theorem ckeep_tyIs (V₂ : EnvV) (n : Name) :
    CKeep C (do
      match ← NatPins.findN C V₂ n with
      | some ci => NatPins.isExpr C ci.cv.type (.const boolName [])
      | none => pure false) := by
  refine ckeep_bind (ckeep_findN hC V₂ n) (fun o => ?_)
  split
  · exact ckeep_isExpr hC _ _
  · exact ckeep_pure _

theorem ckeep_divModEnvGuardH (V₂ : EnvV) (N : Name) (c : Handle) :
    CKeep C (NatPins.divModEnvGuardH C V₂ N c) := by
  simp only [NatPins.divModEnvGuardH]
  refine ckeep_bind (ckeep_natOpGuardH hC V₂ N) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_natOpStoredOkH hC V₂ N c) (fun b2 => ?_)
    split
    · refine ckeep_bind (ckeep_findN hC V₂ _) (fun o => ?_)
      split
      · refine ckeep_bind (ckeep_tyIs hC V₂ _) (fun b3 => ?_)
        split
        · exact ckeep_tyIs hC V₂ _
        · exact ckeep_pure _
      · exact ckeep_pure _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_typePinStoredH (V : EnvV) (hn : Handle) : CKeep C (NatPins.typePinStoredH C V hn) := by
  refine ckeep_bind (ckeep_of_csame (csame_findHd V hn)) (fun o => ?_)
  split
  · exact ckeep_pure _
  · exact ckeep_exprH hC _

theorem ckeep_typePinsInternH : ∀ (ps : List (Name × Expr)), CKeep C (NatPins.typePinsInternH C ps)
  | [] => by simp only [NatPins.typePinsInternH]; exact ckeep_pure _
  | p :: rest => by
    simp only [NatPins.typePinsInternH]
    exact ckeep_bind (ckeep_nameH hC p.1) (fun _ =>
      ckeep_bind (ckeep_exprH hC p.2) (fun _ =>
        ckeep_bind (ckeep_typePinsInternH rest) (fun _ => ckeep_pure _)))

theorem ckeep_typePinsGuardH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (ps : List (Handle × Handle)), CKeep C (NatPins.typePinsGuardH C V fl ps)
  | [] => by simp only [NatPins.typePinsGuardH]; exact ckeep_pure _
  | (hn, ht) :: rest => by
    simp only [NatPins.typePinsGuardH]
    refine ckeep_bind ?_ (fun ok => ?_)
    · refine ckeep_bind (ckeep_of_csame (csame_findHd V hn)) (fun o => ?_)
      split
      · refine ckeep_bind (ckeep_typePinStoredH hC V hn) (fun sty => ?_)
        refine ckeep_bind (ckeep_of_csame (csame_noFvarH sty)) (fun b1 => ?_)
        split
        · refine ckeep_bind (ckeep_of_csame (csame_closed0H ht)) (fun b2 => ?_)
          split
          · refine ckeep_bind (ckeep_of_csame (csame_noFvarH ht)) (fun b3 => ?_)
            split
            · exact ckeep_of_csame (csame_constsResolveH V fl ht)
            · exact ckeep_pure _
          · exact ckeep_pure _
        · exact ckeep_pure _
      · exact ckeep_pure _
    · split
      · exact ckeep_typePinsGuardH V fl rest
      · exact ckeep_pure _

theorem ckeep_divModPinGuardH (V : EnvV) (fl : Bool × Bool × Bool) (pin : Handle)
    (tps : List (Handle × Handle)) : CKeep C (NatPins.divModPinGuardH C V fl pin tps) := by
  refine ckeep_bind (ckeep_of_csame (csame_termGuardH V fl pin)) (fun b => ?_)
  split
  · exact ckeep_typePinsGuardH hC V fl tps
  · exact ckeep_pure _

omit hC in
theorem csame_allResolveH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (hs : List Handle), CSame C (NatPins.allResolveH C V fl hs)
  | [] => by simp only [NatPins.allResolveH]; exact csame_pure _
  | h :: hs => by
    simp only [NatPins.allResolveH]
    refine csame_bind (csame_constsResolveH V fl h) (fun b => ?_)
    split
    · exact csame_allResolveH V fl hs
    · exact csame_pure _

omit hC in
theorem csame_divModCertGuardH (V : EnvV) (fl : Bool × Bool × Bool) (hyps' : List Handle) (eqE' sp : Handle) :
    CSame C (NatPins.divModCertGuardH C V fl hyps' eqE' sp) := by
  refine csame_bind (csame_termGuardH V fl sp) (fun b1 => ?_)
  split
  · refine csame_bind (csame_allResolveH V fl hyps') (fun b2 => ?_)
    split
    · exact csame_constsResolveH V fl eqE'
    · exact csame_pure _
  · exact csame_pure _

omit hC in
theorem csame_certsGuardH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (l : List ((List Handle × Handle) × Handle)), CSame C (NatPins.certsGuardH C V fl l)
  | [] => by simp only [NatPins.certsGuardH]; exact csame_pure _
  | ((hyps', eqE'), sp) :: rest => by
    simp only [NatPins.certsGuardH]
    refine csame_bind (csame_divModCertGuardH V fl hyps' eqE' sp) (fun b => ?_)
    split
    · exact csame_certsGuardH V fl rest
    · exact csame_pure _

theorem ckeep_certAppliedH (sp : Handle) (hyps' : List Handle) :
    CKeep C (NatPins.certAppliedH C sp hyps') := by
  simp only [NatPins.certAppliedH]
  refine ckeep_bind (ckeep_exprH hC _) (fun natTy => ?_)
  refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun xv => ?_)
  refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun yv => ?_)
  refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun b1 => ?_)
  refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun base => ?_)
  split
  · exact ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun _ =>
      ckeep_liftStore hC.store_with internE_flags)
  · exact ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun _ =>
      ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun _ =>
        ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun _ =>
          ckeep_liftStore hC.store_with internE_flags)))
  · exact ckeep_pure _

theorem ckeep_checkDivModCertsH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (stmts : List (List Handle × Handle)) (proofs : List Handle),
      CKeep C (NatPins.checkDivModCertsH C V fl stmts proofs)
  | [], [] => by simp only [NatPins.checkDivModCertsH]; exact ckeep_pure _
  | [], _ :: _ => by simp only [NatPins.checkDivModCertsH]; exact ckeep_pure _
  | _ :: _, [] => by simp only [NatPins.checkDivModCertsH]; exact ckeep_pure _
  | (hyps', eqE') :: srest, sp :: prest => by
    simp only [NatPins.checkDivModCertsH]
    refine ckeep_bind (ckeep_of_csame (csame_divModCertGuardH V fl hyps' eqE' sp)) (fun b1 => ?_)
    split
    · refine ckeep_bind (ckeep_certAppliedH hC sp hyps') (fun ap => ?_)
      refine ckeep_bind (hC.infer V 4 ap) (fun tp => ?_)
      refine ckeep_bind (hC.defeq V 4 tp eqE') (fun b2 => ?_)
      split
      · exact ckeep_checkDivModCertsH V fl srest prest
      · exact ckeep_pure _
    · exact ckeep_pure _

theorem ckeep_checkTypePinsH (V : EnvV) :
    ∀ (tps : List (Handle × Handle)), CKeep C (NatPins.checkTypePinsH C V tps)
  | [] => by simp only [NatPins.checkTypePinsH]; exact ckeep_pure _
  | (hn, ht) :: rest => by
    simp only [NatPins.checkTypePinsH]
    refine ckeep_bind (ckeep_typePinStoredH hC V hn) (fun sty => ?_)
    refine ckeep_bind (hC.defeq V 0 sty ht) (fun b => ?_)
    split
    · exact ckeep_checkTypePinsH V rest
    · exact ckeep_pure _

theorem ckeep_checkDivModPinAtH (V : EnvV) (fl : Bool × Bool × Bool) (value' pin : Handle)
    (tps : List (Handle × Handle)) (stmtsS : List (List Handle × Handle)) (sps : List Handle) :
    CKeep C (NatPins.checkDivModPinAtH C V fl value' pin tps stmtsS sps) := by
  refine ckeep_bind (ckeep_checkTypePinsH hC V tps) (fun b1 => ?_)
  split
  · refine ckeep_bind (hC.defeq V 0 value' pin) (fun b2 => ?_)
    split
    · exact ckeep_checkDivModCertsH hC V fl stmtsS sps
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_stmtsSubstH (N : Name) (c value' : Handle) :
    CKeep C (NatPins.stmtsSubstH C N c value') := by
  simp only [NatPins.stmtsSubstH]
  generalize divModCertStmts N = l
  induction l with
  | nil => simp only [NatPins.stmtsSubstH.go]; exact ckeep_pure _
  | cons q rest ih =>
    simp only [NatPins.stmtsSubstH.go]
    refine ckeep_bind (ckeep_liftStore hC.store_with internExprsT_flags) (fun hs => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with (substConst0ListH_flags _)) (fun hs' => ?_)
    refine ckeep_bind (ckeep_exprH hC _) (fun qh => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with (substConst0H_flags _)) (fun q' => ?_)
    exact ckeep_bind ih (fun _ => ckeep_pure _)

/-- **The pin parse, run inside the core's state.** -/
theorem ckeep_pnVariantW (inl : Handle × Handle) (k : Nat) (pst : Pins.PinSt) :
    CKeep C (NatPins.pnVariantW C inl k pst) := by
  intro s s' a h
  simp only [NatPins.pnVariantW] at h
  split at h
  · next r st₁ pst₁ hp =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, hC.store_with]
    exact pnVariant_flags hp
  · exact nomatch h

/-- **The variant loop declares nothing.** -/
theorem ckeep_divModLoopH (V : EnvV) (fl : Bool × Bool × Bool) (N : Name) (c value' : Handle)
    (stmtsS : List (List Handle × Handle)) (inl : Handle × Handle) :
    ∀ (pins : List NatOpPinSet) (k : Nat) (pst : Pins.PinSt),
      CKeep C (NatPins.divModLoopH C V fl N c value' stmtsS inl k pst pins)
  | [], k, pst => by
    simp only [NatPins.divModLoopH]
    refine ckeep_bind (ckeep_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact ckeep_exitW _
    · exact ckeep_exitW _
  | ps :: rest, k, pst => by
    simp only [NatPins.divModLoopH]
    refine ckeep_bind (ckeep_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact ckeep_exitW _
    · refine ckeep_bind (ckeep_exprH hC _) (fun pin => ?_)
      refine ckeep_bind (ckeep_typePinsInternH hC _) (fun tps => ?_)
      refine ckeep_bind (ckeep_liftStore hC.store_with internExprsT_flags) (fun proofs => ?_)
      refine ckeep_bind (ckeep_liftStore hC.store_with substConstAllListH_flags) (fun sps => ?_)
      refine ckeep_bind ?_ (fun g => ?_)
      · refine ckeep_bind (ckeep_divModPinGuardH hC V fl pin tps) (fun b => ?_)
        split
        · exact ckeep_of_csame (csame_certsGuardH V fl _)
        · exact ckeep_pure _
      · split
        · refine ckeep_bind (ckeep_checkDivModPinAtH hC V fl value' pin tps stmtsS sps) (fun b => ?_)
          split
          · exact ckeep_pure _
          · exact ckeep_divModLoopH V fl N c value' stmtsS inl rest (k + 1) _
        · exact ckeep_divModLoopH V fl N c value' stmtsS inl rest (k + 1) _

/-- **The `Nat.div`/`Nat.mod` pin declares nothing.** -/
theorem ckeep_checkDivModPinH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    CKeep C (NatPins.checkDivModPinH C pins pst inl V ci c) := by
  refine ckeep_bind (ckeep_of_csame (csame_nameOf c)) (fun N => ?_)
  refine ckeep_bind (ckeep_divModEnvGuardH hC _ N c) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_of_csame (csame_findHd _ c)) (fun o => ?_)
    split
    · refine ckeep_bind (ckeep_litFlagsH hC V) (fun fl => ?_)
      refine ckeep_bind (ckeep_stmtsSubstH hC N c _) (fun stmtsS => ?_)
      exact ckeep_divModLoopH hC V fl N c _ stmtsS inl pins 0 pst
    · exact ckeep_exitW _
  · exact ckeep_exitW _

end Core

end ConLecheX86.Prove.F9.ColdKeep
