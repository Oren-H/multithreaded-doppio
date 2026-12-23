import ConLecheX86.M4a.NatPins
import ConLecheX86.Prove.F11.BelowKeep.Base

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.Prove.F11.BelowKeep.NatPinsX

/-- A term node's intern extends the store (`ExtTop`). -/
theorem internE_extTop {st st' : Store} {v : NodeE} {h : Handle} (hi : st.internE v = some (h, st')) :
    ExtTop st st' := intern_extTop hi

/-- A level node's intern extends the store. -/
theorem internL_extTop {st st' : Store} {v : NodeL} {h : Handle} (hi : st.internL v = some (h, st')) :
    ExtTop st st' := intern_extTop hi

/-- A name node's intern extends the store. -/
theorem internN_extTop {st st' : Store} {v : NodeN} {h : Handle} (hi : st.internN v = some (h, st')) :
    ExtTop st st' := intern_extTop hi

/-- A string's intern extends the store. -/
theorem internS_extTop {st st' : Store} {x : String} {h : Handle} (hi : st.internS x = some (h, st')) :
    ExtTop st st' := intern_extTop hi

/-- A byte string's intern extends the store. -/
theorem internB_extTop {st st' : Store} {b : ByteArray} {h : Handle} (hi : st.internB b = some (h, st')) :
    ExtTop st st' := intern_extTop hi

/-- A level list's intern extends the store. -/
theorem internLs_extTop {st st' : Store} {us : List Handle} {h : Handle}
    (hi : st.internLs us = some (h, st')) : ExtTop st st' := intern_extTop hi

/-- **`internNameT` extends the store** (component by component). -/
theorem internNameT_extTop : ∀ (N : Name) {st st' : Store} {h : Handle},
    NatPins.internNameT N st = some (h, st') → ExtTop st st'
  | .anonymous, _, _, _, hi => by
    simp only [NatPins.internNameT] at hi
    exact internN_extTop hi
  | .str p _, _, _, _, hi => by
    simp only [NatPins.internNameT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ => exact (internNameT_extTop p hi₁).trans' ((internS_extTop hi₂).trans' (internN_extTop hi))
      · exact nomatch hi
    · exact nomatch hi
  | .num p _, _, _, _, hi => by
    simp only [NatPins.internNameT] at hi
    split at hi
    · next hi₁ => exact (internNameT_extTop p hi₁).trans' (internN_extTop hi)
    · exact nomatch hi

/-- **A list of names.** -/
theorem internNamesT_extTop : ∀ (Ns : List Name) {st st' : Store} {hs : List Handle},
    NatPins.internNamesT Ns st = some (hs, st') → ExtTop st st'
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
        exact (internNameT_extTop N hi₁).trans' (internNamesT_extTop Ns hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **`internLevelT` extends the store.** -/
theorem internLevelT_extTop : ∀ (u : Level) {st st' : Store} {h : Handle},
    NatPins.internLevelT u st = some (h, st') → ExtTop st st'
  | .zero, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    exact internL_extTop hi
  | .succ u, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ => exact (internLevelT_extTop u hi₁).trans' (internL_extTop hi)
    · exact nomatch hi
  | .max u v, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        exact (internLevelT_extTop u hi₁).trans' ((internLevelT_extTop v hi₂).trans' (internL_extTop hi))
      · exact nomatch hi
    · exact nomatch hi
  | .imax u v, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        exact (internLevelT_extTop u hi₁).trans' ((internLevelT_extTop v hi₂).trans' (internL_extTop hi))
      · exact nomatch hi
    · exact nomatch hi
  | .param n, _, _, _, hi => by
    simp only [NatPins.internLevelT] at hi
    split at hi
    · next hi₁ => exact (internNameT_extTop n hi₁).trans' (internL_extTop hi)
    · exact nomatch hi

/-- **A list of levels.** -/
theorem internLevelsT_extTop : ∀ (us : List Level) {st st' : Store} {hs : List Handle},
    NatPins.internLevelsT us st = some (hs, st') → ExtTop st st'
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
        exact (internLevelT_extTop u hi₁).trans' (internLevelsT_extTop us hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **The level LIST node.** -/
theorem internLsT_extTop {us : List Level} {st st' : Store} {h : Handle}
    (hi : NatPins.internLsT us st = some (h, st')) : ExtTop st st' := by
  simp only [NatPins.internLsT] at hi
  split at hi
  · next hi₁ => exact (internLevelsT_extTop us hi₁).trans' (internLs_extTop hi)
  · exact nomatch hi

/-- **The term intern, with its memo.** The memo is threaded but never read into the store, so the statement
quantifies over both memos and says nothing about them. -/
theorem internExprGo_extTop : ∀ (e : Expr) {st st' : Store} {m m' : NatPins.EMemo} {h : Handle},
    NatPins.internExprGo e st m = some (h, st', m') → ExtTop st st'
  | .bvar _, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [← hi.2.1]
      exact internE_extTop hi₁
    · exact nomatch hi
  | .fvar _ ty, _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internExprGo_extTop ty hi₁).trans' (internE_extTop hi₂)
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
        exact (internLevelT_extTop u hi₁).trans' (internE_extTop hi₂)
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
          exact (internNameT_extTop n hi₁).trans'
            ((internLsT_extTop hi₂).trans' (internE_extTop hi₃))
        · exact nomatch hi
      · exact nomatch hi
    · exact nomatch hi
  | .lit (.natVal _), _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rw [← hi.2.1]
      exact internE_extTop hi₁
    · exact nomatch hi
  | .lit (.strVal _), _, _, _, _, _, hi => by
    simp only [NatPins.internExprGo] at hi
    split at hi
    · next hi₁ =>
      split at hi
      · next hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2.1]
        exact (internS_extTop hi₁).trans' (internE_extTop hi₂)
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
        exact (internB_extTop hi₁).trans' (internE_extTop hi₂)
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
            exact (internExprGo_extTop f hi₁).trans'
              ((internExprGo_extTop a hi₂).trans' (internE_extTop hi₃))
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
            exact (internExprGo_extTop ty hi₁).trans'
              ((internExprGo_extTop b hi₂).trans' (internE_extTop hi₃))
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
            exact (internExprGo_extTop ty hi₁).trans'
              ((internExprGo_extTop b hi₂).trans' (internE_extTop hi₃))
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
              exact (internExprGo_extTop ty hi₁).trans'
                ((internExprGo_extTop v hi₂).trans'
                  ((internExprGo_extTop b hi₃).trans' (internE_extTop hi₄)))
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
            exact (internNameT_extTop sn hi₁).trans'
              ((internExprGo_extTop x hi₂).trans' (internE_extTop hi₃))
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi

/-- **The term intern** (a fresh memo). -/
theorem internExprT_extTop {e : Expr} {st st' : Store} {h : Handle}
    (hi : NatPins.internExprT e st = some (h, st')) : ExtTop st st' := by
  simp only [NatPins.internExprT] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact internExprGo_extTop e hi₁
  · exact nomatch hi

/-- **A list of terms, one memo threaded through.** -/
theorem internExprsGo_extTop : ∀ (es : List Expr) {st st' : Store} {m m' : NatPins.EMemo}
    {hs : List Handle}, NatPins.internExprsGo es st m = some (hs, st', m') → ExtTop st st'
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
        exact (internExprGo_extTop e hi₁).trans' (internExprsGo_extTop es hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **A list of terms** (a fresh memo). -/
theorem internExprsT_extTop {es : List Expr} {st st' : Store} {hs : List Handle}
    (hi : NatPins.internExprsT es st = some (hs, st')) : ExtTop st st' := by
  simp only [NatPins.internExprsT] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact internExprsGo_extTop es hi₁
  · exact nomatch hi

/-- **`substConst0H` extends the store** — the walk on the application spine. Its recursion is on the handle
(`termination_by e`), so the induction is the strong one on `Nat`, as `substConst0H_spec` does. -/
theorem substConst0H_extTop {n r : Handle} : ∀ (e : Handle) {st st' : Store} {e' : Handle},
    NatPins.substConst0H n r st e = some (e', st') → ExtTop st st' := by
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
              exact ((ih f hf hi₁).trans' (ih a ha hi₂)).trans' (internE_extTop hi)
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
        · next => exact (ih x hx hi₁).trans' (internE_extTop hi)
      · exact nomatch hi
    · exact nomatch hi
  · next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [hi.2]

/-- **A list, by `substConst0H`.** -/
theorem substConst0ListH_extTop {n r : Handle} : ∀ (es : List Handle) {st st' : Store}
    {es' : List Handle}, NatPins.substConst0ListH n r es st = some (es', st') → ExtTop st st'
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
        exact (substConst0H_extTop e hi₁).trans' (substConst0ListH_extTop es hi₂)
      · exact nomatch hi
    · exact nomatch hi

theorem xE {st st' : Store} {v : NodeE} {h : Handle} {D : Store}
    (hi : st.internE v = some (h, st')) (hD : ExtTop D st) : ExtTop D st' :=
  hD.trans (internE_extTop hi)

theorem xApp {st st' : Store} {f a h : Handle} {D : Store}
    (hi : st.mkApp f a = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := xE hi hD

theorem xLam {st st' : Store} {ty b h : Handle} {D : Store}
    (hi : st.mkLam ty b = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := xE hi hD

theorem xForallE {st st' : Store} {ty b h : Handle} {D : Store}
    (hi : st.mkForallE ty b = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := xE hi hD

theorem xLetE {st st' : Store} {ty v b h : Handle} {D : Store}
    (hi : st.mkLetE ty v b = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := xE hi hD

theorem xProj {st st' : Store} {sn : Handle} {i : Nat} {e h : Handle} {D : Store}
    (hi : st.mkProj sn i e = some (h, st')) (hD : ExtTop D st) : ExtTop D st' := xE hi hD

/-- **`substConstAllGo` extends the store** — the walk under binders, memoised by handle. Its recursion is on the
handle too, and the memo is threaded without being read into the store. -/
theorem substConstAllGo_xt {n r : Handle} : ∀ (e : Handle) {st st' : Store} {m m' : NatPins.HMemo}
    {e' : Handle} {D : Store}, NatPins.substConstAllGo n r st m e = some (e', st', m') →
    ExtTop D st → ExtTop D st' := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  have ih' : ∀ {st₀ st₁ : Store} {mm mm' : NatPins.HMemo} {x y : Handle} {D : Store},
      NatPins.substConstAllGo n r st₀ mm x = some (y, st₁, mm') → x < e → ExtTop D st₀ →
      ExtTop D st₁ := fun hr hlt hD => ih _ hlt hr hD
  intro st st' m m' e' D hi hD
  rw [NatPins.substConstAllGo] at hi
  repeat' split at hi
  all_goals (try cases hi)
  all_goals solve_by_elim (maxDepth := 20) only [*, xE, xApp, xLam, xForallE, xLetE, xProj, ih']

theorem substConstAllGo_extTop {n r : Handle} (e : Handle) {st st' : Store} {m m' : NatPins.HMemo}
    {e' : Handle} (hi : NatPins.substConstAllGo n r st m e = some (e', st', m')) :
    ExtTop st st' := substConstAllGo_xt e hi (ExtTop.refl _)

/-- **The walk under binders** (a fresh memo). -/
theorem substConstAllH_extTop {n r e : Handle} {st st' : Store} {e' : Handle}
    (hi : NatPins.substConstAllH n r e st = some (e', st')) : ExtTop st st' := by
  simp only [NatPins.substConstAllH] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact substConstAllGo_extTop e hi₁
  · exact nomatch hi

/-- **A list, by the walk under binders, one memo threaded through.** -/
theorem substConstAllListGo_extTop {n r : Handle} : ∀ (es : List Handle) {st st' : Store}
    {m m' : NatPins.HMemo} {es' : List Handle},
    NatPins.substConstAllListGo n r es st m = some (es', st', m') → ExtTop st st'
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
        exact (substConstAllGo_extTop e hi₁).trans' (substConstAllListGo_extTop es hi₂)
      · exact nomatch hi
    · exact nomatch hi

/-- **A list, by the walk under binders** (a fresh memo). -/
theorem substConstAllListH_extTop {n r : Handle} {es : List Handle} {st st' : Store} {es' : List Handle}
    (hi : NatPins.substConstAllListH n r es st = some (es', st')) : ExtTop st st' := by
  simp only [NatPins.substConstAllListH] at hi
  split at hi
  · next hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]
    exact substConstAllListGo_extTop es hi₁
  · exact nomatch hi

/-- **A builder that answers extends the store (`ExtTop`).** -/
abbrev SExt {α : Type} (c : Pins.SB α) : Prop :=
  ∀ (st : Store) (a : α) (st' : Store), c st = some (a, st') → ExtTop st st'

theorem sext_pure {α : Type} (a : α) : SExt (pure a : Pins.SB α) := by
  intro st b st' h
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  rw [h.2]

theorem sext_bind {α β : Type} {c : Pins.SB α} {f : α → Pins.SB β} (hc : SExt c)
    (hf : ∀ a, SExt (f a)) : SExt (c >>= f) := by
  intro st b st' h
  simp only [bind, StateT.bind] at h
  cases hcs : c st with
  | none => rw [hcs] at h; exact nomatch h
  | some p =>
    obtain ⟨a, st₁⟩ := p
    rw [hcs] at h
    exact (hc st a st₁ hcs).trans' (hf a st₁ b st' h)

/-- A store walk lifted into the builder. -/
theorem sext_lift {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ {st : Store} {a : α} {st' : Store}, f st = some (a, st') → ExtTop st st') :
    SExt (Pins.lift f) := fun _ _ _ h => hf h

/-- `need` either answers at once or gives up. -/
theorem sext_need {α : Type} (o : Option α) : SExt (Pins.need o) := by
  intro st a st' h
  simp only [Pins.need] at h
  split at h
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]
  · exact nomatch h

theorem sext_mapM {α β : Type} {f : α → Pins.SB β} (hf : ∀ a, SExt (f a)) :
    ∀ (l : List α), SExt (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact sext_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact sext_bind (hf a) (fun _ => sext_bind (sext_mapM hf l) (fun _ => sext_pure _))

/-- One step of a `do` of the `Option` monad. -/
theorem opt_bind_okX {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl, h⟩

/-- **M1's own name encoder extends the store**, the one the type pins use. -/
theorem encodeN_extTop : ∀ (N : Name) {st st' : Store} {h : Handle},
    st.encodeN N = some (h, st') → ExtTop st st'
  | .anonymous, _, _, _, hi => by
    simp only [Store.encodeN] at hi
    exact internN_extTop hi
  | .str p _, _, _, _, hi => by
    simp only [Store.encodeN, Option.bind_eq_bind] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_okX hi
    obtain ⟨hp, st1⟩ := q1
    obtain ⟨q2, h2, hi⟩ := opt_bind_okX hi
    obtain ⟨hx, st2⟩ := q2
    exact (encodeN_extTop p h1).trans' ((internS_extTop h2).trans' (internN_extTop hi))
  | .num p _, _, _, _, hi => by
    simp only [Store.encodeN, Option.bind_eq_bind] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_okX hi
    obtain ⟨hp, st1⟩ := q1
    exact (encodeN_extTop p h1).trans' (internN_extTop hi)

/-- **One written entry interned.** -/
theorem entH_sext (anonH lzH : Handle) (tab : Array Pins.HVal) (en : Pins.PEnt) :
    SExt (Pins.entH anonH lzH tab en) := by
  have hN : ∀ v : NodeN, SExt (Pins.lift (fun st => st.internN v)) :=
    fun _ => sext_lift internN_extTop
  have hL : ∀ v : NodeL, SExt (Pins.lift (fun st => st.internL v)) :=
    fun _ => sext_lift internL_extTop
  have hE : ∀ v : NodeE, SExt (Pins.lift (fun st => st.internE v)) :=
    fun _ => sext_lift internE_extTop
  have hS : ∀ x : String, SExt (Pins.lift (fun st => st.internS x)) :=
    fun _ => sext_lift internS_extTop
  have hLs : ∀ us : List Handle, SExt (Pins.lift (fun st => st.internLs us)) :=
    fun _ => sext_lift internLs_extTop
  cases en with
  | ns _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (hS _) (fun _ =>
      sext_bind (hN _) (fun _ => sext_pure _)))
  | nn _ _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hN _) (fun _ => sext_pure _))
  | ls _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hL _) (fun _ => sext_pure _))
  | lM _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hL _) (fun _ => sext_pure _)))
  | lI _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hL _) (fun _ => sext_pure _)))
  | lp _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hL _) (fun _ => sext_pure _))
  | b _ => exact sext_bind (hE _) (fun _ => sext_pure _)
  | f _ _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))
  | s _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))
  | c _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hLs _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))))
  | a _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))
  | lam _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))
  | fa _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))
  | le _ _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (sext_need _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))))
  | ln _ => exact sext_bind (hE _) (fun _ => sext_pure _)
  | lstr _ => exact sext_bind (hS _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))
  | p _ _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))

/-- **The table of a blob's handles.** -/
theorem tabH_sext (anonH lzH : Handle) : ∀ (tab : Array Pins.HVal) (es : List Pins.PEnt),
    SExt (Pins.tabH anonH lzH tab es)
  | _, [] => by simp only [Pins.tabH]; exact sext_pure _
  | tab, en :: es => by
    simp only [Pins.tabH]
    exact sext_bind (entH_sext anonH lzH tab en) (fun v => tabH_sext anonH lzH _ es)

/-- **A blob interned.** -/
theorem blobH_sext (anonH lzH : Handle) (bl : Pins.PBlob) : SExt (Pins.blobH anonH lzH bl) :=
  sext_bind (tabH_sext anonH lzH _ bl.ents) (fun _ => sext_need _)

/-- **A type pin's name interned.** -/
theorem nameH_sext (n : Name) : SExt (Pins.nameH n) := sext_lift (encodeN_extTop n)

/-- **One operation object interned.** -/
theorem opH_sext (anonH lzH : Handle) (o : Pins.POp) : SExt (Pins.opH anonH lzH o) := by
  simp only [Pins.opH]
  refine sext_bind (sext_need _) (fun _ => ?_)
  refine sext_bind (blobH_sext anonH lzH o.pin) (fun _ => ?_)
  refine sext_bind (sext_mapM (fun b => blobH_sext anonH lzH b) o.proofs) (fun _ => ?_)
  refine sext_bind (sext_mapM (fun p => ?_) o.typePins) (fun _ => sext_pure _)
  exact sext_bind (sext_need _) (fun n =>
    sext_bind (nameH_sext n) (fun _ =>
      sext_bind (blobH_sext anonH lzH p.2) (fun _ => sext_pure _)))

/-- **One variant interned.** -/
theorem setH_sext (anonH lzH : Handle) (d : Pins.PDump) : SExt (Pins.setH anonH lzH d) := by
  simp only [Pins.setH]
  refine sext_bind (sext_lift internS_extTop) (fun _ => ?_)
  refine sext_bind (sext_mapM (fun o => opH_sext anonH lzH o) d.ops) (fun _ => ?_)
  exact sext_bind (sext_need _) (fun _ => sext_pure _)

/-- **`pn_variant` extends the store**: a variant already parsed is a read; a fresh one is the parse and
`setH`'s interns. -/
theorem pnVariant_extTop {anonH lzH : Handle} {k : Nat} {st st' : Store} {ps ps' : Pins.PinSt}
    {r : Option Pins.PinSetH} (h : Pins.pnVariant anonH lzH k st ps = .ok (r, st', ps')) :
    ExtTop st st' := by
  simp only [Pins.pnVariant] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals (first
    | exact ExtTop.refl' _
    | exact setH_sext _ _ _ _ _ _ ‹_›)

section Core

variable (C : CoreI)

/-- **A run of a working-model function extends the core's store (`ExtTop`).** -/
abbrev CExt {α : Type} (c : WM C.CS α) : Prop :=
  Keeps (fun s s' : C.CS => ExtTop (C.store s) (C.store s')) c

/-- **A run hands the state back untouched** — the readers and the guards. -/
abbrev CRead {α : Type} (c : WM C.CS α) : Prop := Keeps (fun s s' : C.CS => s' = s) c

variable {C}

theorem cext_of_cread {α : Type} {c : WM C.CS α} (h : CRead C c) : CExt C c :=
  keeps_mono (fun _ _ he => extTop_of_eq (congrArg C.store he)) h

theorem cread_pure {α : Type} (a : α) : CRead C (pure a) :=
  keeps_pure (fun s s' : C.CS => s' = s) (fun _ => rfl) a

theorem cread_bind {α β : Type} {c : WM C.CS α} {f : α → WM C.CS β} (hc : CRead C c)
    (hf : ∀ a, CRead C (f a)) : CRead C (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h2.trans h1) hc hf

theorem cext_pure {α : Type} (a : α) : CExt C (pure a) :=
  keeps_pure (fun s s' : C.CS => ExtTop (C.store s) (C.store s')) (fun _ => ExtTop.refl _) a

theorem cext_bind {α β : Type} {c : WM C.CS α} {f : α → WM C.CS β} (hc : CExt C c)
    (hf : ∀ a, CExt C (f a)) : CExt C (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h1.trans h2) hc hf

/-- A give-up never answers, so it keeps everything. -/
theorem cext_exitW {α : Type} (x : Exit) : CExt C (NatPins.exitW (σ := C.CS) (α := α) x) := by
  intro s s' a h
  exact nomatch h

theorem cread_exitW {α : Type} (x : Exit) : CRead C (NatPins.exitW (σ := C.CS) (α := α) x) := by
  intro s s' a h
  exact nomatch h

/-- **A store walk run inside the core's state keeps what the walk keeps.** -/
theorem cext_liftStore (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
    {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ {st : Store} {a : α} {st' : Store}, f st = some (a, st') → ExtTop st st') :
    CExt C (C.liftStore f) := by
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
`leqL`) extend the store (`ExtTop`). At the checker's core both are discharged with no hypothesis. -/
structure CoreExt (C : CoreI) : Prop where
  store_with : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st
  infer : ∀ V d h, CExt C (C.infer V d h)
  defeq : ∀ V d a b, CExt C (C.defeq V d a b)

/-! ## 3. The readers and the guards -/

theorem cread_getSt : CRead C (NatPins.getSt C) := by
  intro s s' a h
  simp only [NatPins.getSt, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem cread_nameOf (h : Handle) : CRead C (NatPins.nameOf C h) := by
  intro s s' a hr
  simp only [NatPins.nameOf] at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
  · exact nomatch hr

theorem cread_namesOf (hs : List Handle) : CRead C (NatPins.namesOf C hs) := by
  intro s s' a hr
  simp only [NatPins.namesOf] at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
  · exact nomatch hr

theorem cread_findHd (V : EnvV) (c : Handle) : CRead C (NatPins.findHd C V c) :=
  cread_bind cread_getSt (fun _ => cread_pure _)

theorem cread_constsResolveH (V : EnvV) (fl : Bool × Bool × Bool) (e : Handle) :
    CRead C (NatPins.constsResolveH C V fl e) := by
  intro s s' a hr
  simp only [NatPins.constsResolveH] at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
  · exact nomatch hr

theorem cread_closed0H (e : Handle) : CRead C (NatPins.closed0H C e) := by
  intro s s' a hr
  simp only [NatPins.closed0H] at hr
  split at hr
  · exact nomatch hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm

theorem cread_noFvarH (e : Handle) : CRead C (NatPins.noFvarH C e) := by
  intro s s' a h
  simp only [NatPins.noFvarH, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- The four syntactic guards of a pinned term read the store and nothing else. -/
theorem cread_termGuardH (V : EnvV) (fl : Bool × Bool × Bool) (e : Handle) :
    CRead C (NatPins.termGuardH C V fl e) := by
  refine cread_bind (cread_closed0H e) (fun b1 => ?_)
  split
  · refine cread_bind (cread_noFvarH e) (fun b2 => ?_)
    split
    · refine cread_bind cread_getSt (fun st => ?_)
      split
      · exact cread_constsResolveH V fl e
      · exact cread_pure _
    · exact cread_pure _
  · exact cread_pure _

variable (hC : CoreExt C)
include hC

theorem cext_nameH (N : Name) : CExt C (NatPins.nameH C N) :=
  cext_liftStore hC.store_with (internNameT_extTop N)

theorem cext_exprH (e : Expr) : CExt C (NatPins.exprH C e) :=
  cext_liftStore hC.store_with internExprT_extTop

theorem cext_findN (V : EnvV) (N : Name) : CExt C (NatPins.findN C V N) :=
  cext_bind (cext_nameH hC N) (fun _ =>
    cext_bind (cext_of_cread cread_getSt) (fun _ => cext_pure _))

theorem cext_isExpr (h : Handle) (T : Expr) : CExt C (NatPins.isExpr C h T) :=
  cext_bind (cext_exprH hC T) (fun _ => cext_pure _)

theorem cext_matchesPinH (cv : CValH) (pin : ConstantVal) : CExt C (NatPins.matchesPinH C cv pin) := by
  refine cext_bind (cext_of_cread (cread_nameOf cv.name)) (fun n => ?_)
  split
  · refine cext_bind (cext_of_cread (cread_namesOf cv.lps)) (fun lps => ?_)
    split
    · exact cext_isExpr hC _ _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_natIndOkH (o : Option CInfoH) : CExt C (NatPins.natIndOkH C o) := by
  simp only [NatPins.natIndOkH]
  split
  · split
    · exact cext_isExpr hC _ _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_natZeroOkH (o : Option CInfoH) : CExt C (NatPins.natZeroOkH C o) := by
  simp only [NatPins.natZeroOkH]
  split
  · split
    · exact cext_isExpr hC _ _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_natSuccOkH (o : Option CInfoH) : CExt C (NatPins.natSuccOkH C o) := by
  simp only [NatPins.natSuccOkH]
  split
  · split
    · exact cext_isExpr hC _ _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_natLitSupportedH (V : EnvV) : CExt C (NatPins.natLitSupportedH C V) := by
  refine cext_bind (cext_findN hC V _) (fun o1 => cext_bind (cext_natIndOkH hC o1) (fun b1 => ?_))
  split
  · refine cext_bind (cext_findN hC V _) (fun o2 => cext_bind (cext_natZeroOkH hC o2) (fun b2 => ?_))
    split
    · exact cext_bind (cext_findN hC V _) (fun o3 => cext_natSuccOkH hC o3)
    · exact cext_pure _
  · exact cext_pure _

theorem cext_allFoundH (V : EnvV) : ∀ (ns : List Name), CExt C (NatPins.allFoundH C V ns)
  | [] => by simp only [NatPins.allFoundH]; exact cext_pure _
  | n :: ns => by
    simp only [NatPins.allFoundH]
    refine cext_bind (cext_findN hC V n) (fun o => ?_)
    split
    · exact cext_allFoundH V ns
    · exact cext_pure _

theorem cext_litFlagsH (V : EnvV) : CExt C (NatPins.litFlagsH C V) :=
  cext_bind (cext_allFoundH hC V _) (fun _ =>
    cext_bind (cext_allFoundH hC V _) (fun _ =>
      cext_bind (cext_allFoundH hC V _) (fun _ => cext_pure _)))

theorem cext_boolCtorOkH (V : EnvV) (n : Name) : CExt C (NatPins.boolCtorOkH C V n) := by
  refine cext_bind (cext_findN hC V n) (fun o => ?_)
  split
  · split
    · exact cext_isExpr hC _ _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_natOpGuardH (V : EnvV) (N : Name) : CExt C (NatPins.natOpGuardH C V N) := by
  refine cext_bind (cext_natLitSupportedH hC V) (fun b1 => ?_)
  split
  · refine cext_bind (cext_allFoundH hC V _) (fun b2 => ?_)
    split
    · split
      · refine cext_bind (cext_boolCtorOkH hC V _) (fun b3 => ?_)
        split
        · exact cext_boolCtorOkH hC V _
        · exact cext_pure _
      · exact cext_pure _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_natOpCodH (V : EnvV) (N : Name) (e : Handle) : CExt C (NatPins.natOpCodH C V N e) := by
  simp only [NatPins.natOpCodH]
  split
  · refine cext_bind (cext_isExpr hC _ _) (fun b1 => ?_)
    split
    · refine cext_bind (cext_findN hC V _) (fun o => ?_)
      split
      · split
        · exact cext_isExpr hC _ _
        · exact cext_pure _
      · exact cext_pure _
    · exact cext_pure _
  · exact cext_isExpr hC _ _

theorem cext_natOpTyPinnedH (V : EnvV) (N : Name) (ty : Handle) :
    CExt C (NatPins.natOpTyPinnedH C V N ty) := by
  simp only [NatPins.natOpTyPinnedH]
  refine cext_bind (cext_of_cread cread_getSt) (fun st => ?_)
  split
  · split
    · refine cext_bind (cext_isExpr hC _ _) (fun b1 => ?_)
      split
      · exact cext_natOpCodH hC V N _
      · exact cext_pure _
    · exact cext_pure _
  · split
    · split
      · refine cext_bind (cext_isExpr hC _ _) (fun b1 => ?_)
        split
        · refine cext_bind (cext_isExpr hC _ _) (fun b2 => ?_)
          split
          · exact cext_natOpCodH hC V N _
          · exact cext_pure _
        · exact cext_pure _
      · exact cext_pure _
    · exact cext_pure _

theorem cext_natOpStoredOkH (V : EnvV) (N : Name) (c : Handle) :
    CExt C (NatPins.natOpStoredOkH C V N c) := by
  refine cext_bind (cext_of_cread (cread_findHd V c)) (fun o => ?_)
  split
  · split
    · exact cext_natOpTyPinnedH hC V N _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_certifyNatEqsH (V : EnvV) : ∀ (eqs : List (Handle × Handle)),
    CExt C (NatPins.certifyNatEqsH C V eqs)
  | [] => by simp only [NatPins.certifyNatEqsH]; exact cext_pure _
  | (a, b) :: rest => by
    simp only [NatPins.certifyNatEqsH]
    refine cext_bind (hC.defeq V 2 a b) (fun ok => ?_)
    split
    · exact cext_certifyNatEqsH V rest
    · exact cext_pure _

theorem cext_natEqsH (N : Name) (c value' : Handle) : CExt C (NatPins.natEqsH C N c value') := by
  simp only [NatPins.natEqsH]
  generalize natOpEquations 0 N = eqs
  induction eqs with
  | nil => simp only [NatPins.natEqsH.go]; exact cext_pure _
  | cons eq rest ih =>
    simp only [NatPins.natEqsH.go]
    refine cext_bind (cext_exprH hC _) (fun a => ?_)
    refine cext_bind (cext_exprH hC _) (fun b => ?_)
    refine cext_bind (cext_liftStore hC.store_with (substConst0H_extTop _)) (fun a' => ?_)
    refine cext_bind (cext_liftStore hC.store_with (substConst0H_extTop _)) (fun b' => ?_)
    exact cext_bind ih (fun _ => cext_pure _)

/-- **The structural-`Nat` block of the definition arm extends the store.** -/
theorem cext_natOpArmH (V : EnvV) (ci : CInfoH) (c : Handle) :
    CExt C (NatPins.natOpArmH C V ci c) := by
  refine cext_bind (cext_of_cread (cread_nameOf c)) (fun N => ?_)
  refine cext_bind (cext_natOpGuardH hC _ N) (fun b1 => ?_)
  split
  · refine cext_bind (cext_natOpStoredOkH hC _ N c) (fun b2 => ?_)
    split
    · refine cext_bind (cext_of_cread (cread_findHd _ c)) (fun o => ?_)
      split
      · refine cext_bind (cext_natEqsH hC N c _) (fun eqs => ?_)
        refine cext_bind (cext_certifyNatEqsH hC V eqs) (fun b3 => ?_)
        split
        · exact cext_pure _
        · exact cext_exitW _
      · exact cext_exitW _
    · exact cext_exitW _
  · exact cext_exitW _

theorem cext_reduceStoredOkH (V₂ : EnvV) (N : Name) (c : Handle) :
    CExt C (NatPins.reduceStoredOkH C V₂ N c) := by
  refine cext_bind (cext_of_cread (cread_findHd V₂ c)) (fun o => ?_)
  split
  · exact cext_matchesPinH hC _ _
  · exact cext_pure _

theorem cext_reduceElemOkH (V : EnvV) (N : Name) : CExt C (NatPins.reduceElemOkH C V N) := by
  simp only [NatPins.reduceElemOkH]
  split
  · refine cext_bind (cext_findN hC V _) (fun o => ?_)
    split
    · exact cext_matchesPinH hC _ _
    · exact cext_pure _
  · refine cext_bind (cext_findN hC V _) (fun o => ?_)
    split
    · exact cext_matchesPinH hC _ _
    · exact cext_pure _

/-- **The compiler-trust pin extends the store.** -/
theorem cext_checkReducePinH (V : EnvV) (ci : CInfoH) (c value : Handle) :
    CExt C (NatPins.checkReducePinH C V ci c value) := by
  refine cext_bind (cext_of_cread (cread_nameOf c)) (fun N => ?_)
  refine cext_bind (cext_reduceStoredOkH hC _ N c) (fun b1 => ?_)
  split
  · refine cext_bind (cext_reduceElemOkH hC V N) (fun b2 => ?_)
    split
    · refine cext_bind (cext_litFlagsH hC V) (fun fl => ?_)
      refine cext_bind (cext_exprH hC _) (fun pin => ?_)
      refine cext_bind (cext_of_cread (cread_termGuardH V fl pin)) (fun b3 => ?_)
      split
      · refine cext_bind (hC.defeq V 0 value pin) (fun b4 => ?_)
        split
        · refine cext_bind (cext_exprH hC _) (fun xv => ?_)
          refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun vx => ?_)
          refine cext_bind (hC.defeq V 1 vx xv) (fun b5 => ?_)
          split
          · exact cext_pure _
          · exact cext_exitW _
        · exact cext_exitW _
      · exact cext_exitW _
    · exact cext_exitW _
  · exact cext_exitW _

/-- The guard both divMod arms run on a name at the overlay view. -/
theorem cext_tyIs (V₂ : EnvV) (n : Name) :
    CExt C (do
      match ← NatPins.findN C V₂ n with
      | some ci => NatPins.isExpr C ci.cv.type (.const boolName [])
      | none => pure false) := by
  refine cext_bind (cext_findN hC V₂ n) (fun o => ?_)
  split
  · exact cext_isExpr hC _ _
  · exact cext_pure _

theorem cext_divModEnvGuardH (V₂ : EnvV) (N : Name) (c : Handle) :
    CExt C (NatPins.divModEnvGuardH C V₂ N c) := by
  simp only [NatPins.divModEnvGuardH]
  refine cext_bind (cext_natOpGuardH hC V₂ N) (fun b1 => ?_)
  split
  · refine cext_bind (cext_natOpStoredOkH hC V₂ N c) (fun b2 => ?_)
    split
    · refine cext_bind (cext_findN hC V₂ _) (fun o => ?_)
      split
      · refine cext_bind (cext_tyIs hC V₂ _) (fun b3 => ?_)
        split
        · exact cext_tyIs hC V₂ _
        · exact cext_pure _
      · exact cext_pure _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_typePinStoredH (V : EnvV) (hn : Handle) : CExt C (NatPins.typePinStoredH C V hn) := by
  refine cext_bind (cext_of_cread (cread_findHd V hn)) (fun o => ?_)
  split
  · exact cext_pure _
  · exact cext_exprH hC _

theorem cext_typePinsInternH : ∀ (ps : List (Name × Expr)), CExt C (NatPins.typePinsInternH C ps)
  | [] => by simp only [NatPins.typePinsInternH]; exact cext_pure _
  | p :: rest => by
    simp only [NatPins.typePinsInternH]
    exact cext_bind (cext_nameH hC p.1) (fun _ =>
      cext_bind (cext_exprH hC p.2) (fun _ =>
        cext_bind (cext_typePinsInternH rest) (fun _ => cext_pure _)))

theorem cext_typePinsGuardH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (ps : List (Handle × Handle)), CExt C (NatPins.typePinsGuardH C V fl ps)
  | [] => by simp only [NatPins.typePinsGuardH]; exact cext_pure _
  | (hn, ht) :: rest => by
    simp only [NatPins.typePinsGuardH]
    refine cext_bind ?_ (fun ok => ?_)
    · refine cext_bind (cext_of_cread (cread_findHd V hn)) (fun o => ?_)
      split
      · refine cext_bind (cext_typePinStoredH hC V hn) (fun sty => ?_)
        refine cext_bind (cext_of_cread (cread_noFvarH sty)) (fun b1 => ?_)
        split
        · refine cext_bind (cext_of_cread (cread_closed0H ht)) (fun b2 => ?_)
          split
          · refine cext_bind (cext_of_cread (cread_noFvarH ht)) (fun b3 => ?_)
            split
            · exact cext_of_cread (cread_constsResolveH V fl ht)
            · exact cext_pure _
          · exact cext_pure _
        · exact cext_pure _
      · exact cext_pure _
    · split
      · exact cext_typePinsGuardH V fl rest
      · exact cext_pure _

theorem cext_divModPinGuardH (V : EnvV) (fl : Bool × Bool × Bool) (pin : Handle)
    (tps : List (Handle × Handle)) : CExt C (NatPins.divModPinGuardH C V fl pin tps) := by
  refine cext_bind (cext_of_cread (cread_termGuardH V fl pin)) (fun b => ?_)
  split
  · exact cext_typePinsGuardH hC V fl tps
  · exact cext_pure _

omit hC in
theorem cread_allResolveH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (hs : List Handle), CRead C (NatPins.allResolveH C V fl hs)
  | [] => by simp only [NatPins.allResolveH]; exact cread_pure _
  | h :: hs => by
    simp only [NatPins.allResolveH]
    refine cread_bind (cread_constsResolveH V fl h) (fun b => ?_)
    split
    · exact cread_allResolveH V fl hs
    · exact cread_pure _

omit hC in
theorem cread_divModCertGuardH (V : EnvV) (fl : Bool × Bool × Bool) (hyps' : List Handle) (eqE' sp : Handle) :
    CRead C (NatPins.divModCertGuardH C V fl hyps' eqE' sp) := by
  refine cread_bind (cread_termGuardH V fl sp) (fun b1 => ?_)
  split
  · refine cread_bind (cread_allResolveH V fl hyps') (fun b2 => ?_)
    split
    · exact cread_constsResolveH V fl eqE'
    · exact cread_pure _
  · exact cread_pure _

omit hC in
theorem cread_certsGuardH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (l : List ((List Handle × Handle) × Handle)), CRead C (NatPins.certsGuardH C V fl l)
  | [] => by simp only [NatPins.certsGuardH]; exact cread_pure _
  | ((hyps', eqE'), sp) :: rest => by
    simp only [NatPins.certsGuardH]
    refine cread_bind (cread_divModCertGuardH V fl hyps' eqE' sp) (fun b => ?_)
    split
    · exact cread_certsGuardH V fl rest
    · exact cread_pure _

theorem cext_certAppliedH (sp : Handle) (hyps' : List Handle) :
    CExt C (NatPins.certAppliedH C sp hyps') := by
  simp only [NatPins.certAppliedH]
  refine cext_bind (cext_exprH hC _) (fun natTy => ?_)
  refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun xv => ?_)
  refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun yv => ?_)
  refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun b1 => ?_)
  refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun base => ?_)
  split
  · exact cext_bind (cext_liftStore hC.store_with internE_extTop) (fun _ =>
      cext_liftStore hC.store_with internE_extTop)
  · exact cext_bind (cext_liftStore hC.store_with internE_extTop) (fun _ =>
      cext_bind (cext_liftStore hC.store_with internE_extTop) (fun _ =>
        cext_bind (cext_liftStore hC.store_with internE_extTop) (fun _ =>
          cext_liftStore hC.store_with internE_extTop)))
  · exact cext_pure _

theorem cext_checkDivModCertsH (V : EnvV) (fl : Bool × Bool × Bool) :
    ∀ (stmts : List (List Handle × Handle)) (proofs : List Handle),
      CExt C (NatPins.checkDivModCertsH C V fl stmts proofs)
  | [], [] => by simp only [NatPins.checkDivModCertsH]; exact cext_pure _
  | [], _ :: _ => by simp only [NatPins.checkDivModCertsH]; exact cext_pure _
  | _ :: _, [] => by simp only [NatPins.checkDivModCertsH]; exact cext_pure _
  | (hyps', eqE') :: srest, sp :: prest => by
    simp only [NatPins.checkDivModCertsH]
    refine cext_bind (cext_of_cread (cread_divModCertGuardH V fl hyps' eqE' sp)) (fun b1 => ?_)
    split
    · refine cext_bind (cext_certAppliedH hC sp hyps') (fun ap => ?_)
      refine cext_bind (hC.infer V 4 ap) (fun tp => ?_)
      refine cext_bind (hC.defeq V 4 tp eqE') (fun b2 => ?_)
      split
      · exact cext_checkDivModCertsH V fl srest prest
      · exact cext_pure _
    · exact cext_pure _

theorem cext_checkTypePinsH (V : EnvV) :
    ∀ (tps : List (Handle × Handle)), CExt C (NatPins.checkTypePinsH C V tps)
  | [] => by simp only [NatPins.checkTypePinsH]; exact cext_pure _
  | (hn, ht) :: rest => by
    simp only [NatPins.checkTypePinsH]
    refine cext_bind (cext_typePinStoredH hC V hn) (fun sty => ?_)
    refine cext_bind (hC.defeq V 0 sty ht) (fun b => ?_)
    split
    · exact cext_checkTypePinsH V rest
    · exact cext_pure _

theorem cext_checkDivModPinAtH (V : EnvV) (fl : Bool × Bool × Bool) (value' pin : Handle)
    (tps : List (Handle × Handle)) (stmtsS : List (List Handle × Handle)) (sps : List Handle) :
    CExt C (NatPins.checkDivModPinAtH C V fl value' pin tps stmtsS sps) := by
  refine cext_bind (cext_checkTypePinsH hC V tps) (fun b1 => ?_)
  split
  · refine cext_bind (hC.defeq V 0 value' pin) (fun b2 => ?_)
    split
    · exact cext_checkDivModCertsH hC V fl stmtsS sps
    · exact cext_pure _
  · exact cext_pure _

theorem cext_stmtsSubstH (N : Name) (c value' : Handle) :
    CExt C (NatPins.stmtsSubstH C N c value') := by
  simp only [NatPins.stmtsSubstH]
  generalize divModCertStmts N = l
  induction l with
  | nil => simp only [NatPins.stmtsSubstH.go]; exact cext_pure _
  | cons q rest ih =>
    simp only [NatPins.stmtsSubstH.go]
    refine cext_bind (cext_liftStore hC.store_with internExprsT_extTop) (fun hs => ?_)
    refine cext_bind (cext_liftStore hC.store_with (substConst0ListH_extTop _)) (fun hs' => ?_)
    refine cext_bind (cext_exprH hC _) (fun qh => ?_)
    refine cext_bind (cext_liftStore hC.store_with (substConst0H_extTop _)) (fun q' => ?_)
    exact cext_bind ih (fun _ => cext_pure _)

/-- **The pin parse, run inside the core's state.** -/
theorem cext_pnVariantW (inl : Handle × Handle) (k : Nat) (pst : Pins.PinSt) :
    CExt C (NatPins.pnVariantW C inl k pst) := by
  intro s s' a h
  simp only [NatPins.pnVariantW] at h
  split at h
  · next r st₁ pst₁ hp =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, hC.store_with]
    exact pnVariant_extTop hp
  · exact nomatch h

/-- **The variant loop extends the store.** -/
theorem cext_divModLoopH (V : EnvV) (fl : Bool × Bool × Bool) (N : Name) (c value' : Handle)
    (stmtsS : List (List Handle × Handle)) (inl : Handle × Handle) :
    ∀ (pins : List NatOpPinSet) (k : Nat) (pst : Pins.PinSt),
      CExt C (NatPins.divModLoopH C V fl N c value' stmtsS inl k pst pins)
  | [], k, pst => by
    simp only [NatPins.divModLoopH]
    refine cext_bind (cext_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact cext_exitW _
    · exact cext_exitW _
  | ps :: rest, k, pst => by
    simp only [NatPins.divModLoopH]
    refine cext_bind (cext_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact cext_exitW _
    · refine cext_bind (cext_exprH hC _) (fun pin => ?_)
      refine cext_bind (cext_typePinsInternH hC _) (fun tps => ?_)
      refine cext_bind (cext_liftStore hC.store_with internExprsT_extTop) (fun proofs => ?_)
      refine cext_bind (cext_liftStore hC.store_with substConstAllListH_extTop) (fun sps => ?_)
      refine cext_bind ?_ (fun g => ?_)
      · refine cext_bind (cext_divModPinGuardH hC V fl pin tps) (fun b => ?_)
        split
        · exact cext_of_cread (cread_certsGuardH V fl _)
        · exact cext_pure _
      · split
        · refine cext_bind (cext_checkDivModPinAtH hC V fl value' pin tps stmtsS sps) (fun b => ?_)
          split
          · exact cext_pure _
          · exact cext_divModLoopH V fl N c value' stmtsS inl rest (k + 1) _
        · exact cext_divModLoopH V fl N c value' stmtsS inl rest (k + 1) _

/-- **The `Nat.div`/`Nat.mod` pin extends the store.** -/
theorem cext_checkDivModPinH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    (V : EnvV) (ci : CInfoH) (c : Handle) :
    CExt C (NatPins.checkDivModPinH C pins pst inl V ci c) := by
  refine cext_bind (cext_of_cread (cread_nameOf c)) (fun N => ?_)
  refine cext_bind (cext_divModEnvGuardH hC _ N c) (fun b1 => ?_)
  split
  · refine cext_bind (cext_of_cread (cread_findHd _ c)) (fun o => ?_)
    split
    · refine cext_bind (cext_litFlagsH hC V) (fun fl => ?_)
      refine cext_bind (cext_stmtsSubstH hC N c _) (fun stmtsS => ?_)
      exact cext_divModLoopH hC V fl N c _ stmtsS inl pins 0 pst
    · exact cext_exitW _
  · exact cext_exitW _

end Core

end ConLecheX86.Prove.F11.BelowKeep.NatPinsX
