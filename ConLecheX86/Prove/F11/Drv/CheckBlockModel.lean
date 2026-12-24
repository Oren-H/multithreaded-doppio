-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
-- Some lemmas follow Batteries (https://github.com/leanprover-community/batteries, commit b4b25a3).
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.G4Callees
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.CheckBlock

/-! ## The overlay grown by pushes -/

/-- `fe'` is `fe` with constants consed in front of its overlay; nothing else differs. -/
def OvlX (fe fe' : EnvV) : Prop := ∃ cs : List CInfoH, fe' = { fe with ovl := cs ++ fe.ovl }

theorem OvlX.refl (fe : EnvV) : OvlX fe fe := ⟨[], by cases fe; rfl⟩

theorem OvlX.trans {a b c : EnvV} (h1 : OvlX a b) (h2 : OvlX b c) : OvlX a c := by
  obtain ⟨cs1, rfl⟩ := h1
  obtain ⟨cs2, rfl⟩ := h2
  exact ⟨cs2 ++ cs1, by simp only [List.append_assoc]⟩

theorem OvlX.push (fe : EnvV) (c : CInfoH) : OvlX fe (fe.push c) := ⟨[c], rfl⟩

theorem OvlX.popOvlTo {fe fe' : EnvV} (h : OvlX fe fe') : fe'.popOvlTo fe.ovl.length = fe := by
  obtain ⟨cs, rfl⟩ := h
  cases fe
  simp only [EnvV.popOvlTo, List.length_append, Nat.add_sub_cancel, List.drop_left]

/-! ## The model's runs -/

section ModelRuns

variable {σ : Type}

theorem cb_am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem cb_am_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem cb_am_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

end ModelRuns

/-! ## Postconditions of successful runs -/

section Post

variable {σ : Type}

/-- Every successful run of `x` answers a value satisfying `P`. -/
def cbPost {α : Type} (x : AM σ α) (P : α → Prop) : Prop := ∀ s a s', x s = .ok (a, s') → P a

theorem cbPost_bind {α β : Type} {x : AM σ α} {f : α → AM σ β} {Q : α → Prop} {P : β → Prop}
    (hx : cbPost x Q) (hf : ∀ a, Q a → cbPost (f a) P) : cbPost (x >>= f) P := by
  intro s b s' h
  obtain ⟨a, s₁, h1, h2⟩ := cb_am_bind_ok h
  exact hf a (hx s a s₁ h1) s₁ b s' h2

theorem cbPost_any {α : Type} (x : AM σ α) : cbPost x (fun _ => True) := fun _ _ _ _ => trivial

theorem cbPost_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : cbPost (Pure.pure a : AM σ α) P := by
  intro s b s' hr
  obtain ⟨rfl, -⟩ := cb_am_pure_ok hr
  exact h

theorem cbPost_mono {α : Type} {x : AM σ α} {P Q : α → Prop} (h : cbPost x P) (hPQ : ∀ a, P a → Q a) :
    cbPost x Q := fun s a s' hr => hPQ a (h s a s' hr)

theorem cbPost_fail {α : Type} (e : CheckError) (P : α → Prop) : cbPost (fail e : AM σ α) P := by
  intro s a s' h
  have e' : (fail e : AM σ α) s = .error e.exit := rfl
  rw [e'] at h
  exact nomatch h

theorem cbPost_fail_bind {α β : Type} (e : CheckError) (f : α → AM σ β) (P : β → Prop) :
    cbPost (fail e >>= f) P :=
  cbPost_bind (cbPost_fail e (fun _ => False)) (fun _ h => h.elim)

end Post

/-! ## The pushes, counted -/

theorem consSumCtors_ovl (nP : Nat) (T : Handle) :
    ∀ (cs : List (CValH × Nat)) (fe : EnvV), OvlX fe (consSumCtors nP T cs fe)
  | [], fe => OvlX.refl fe
  | c :: cs, fe => by
    rw [consSumCtors]
    exact (OvlX.push fe _).trans (consSumCtors_ovl nP T cs _)

theorem consBlockCtors_ovl (nP : Nat) :
    ∀ (gs : List (Handle × List (CValH × Nat))) (fe : EnvV), OvlX fe (consBlockCtors nP gs fe)
  | [], fe => OvlX.refl fe
  | (T, cl) :: gs, fe => by
    rw [consBlockCtors]
    exact (consSumCtors_ovl nP T cl fe).trans (consBlockCtors_ovl nP gs _)

section
variable {σ : Type} [IndCtx σ]

theorem consBlockInds_post (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cvs : List CValH) (i : Nat) (fe : EnvV), cbPost (consBlockInds p₁ isRec cvs i fe : AM σ EnvV) (OvlX fe)
  | [], i, fe => by
    rw [consBlockInds]
    exact cbPost_pure (OvlX.refl fe)
  | cv :: rest, i, fe => by
    rw [consBlockInds]
    refine cbPost_bind (cbPost_any _) fun caps _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    exact cbPost_mono (consBlockInds_post p₁ isRec rest (i + 1) _) fun fe' h => (OvlX.push fe _).trans h

/-! ## The members' formers reduced: only the type of each `cvT` changes -/

inductive cbForall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : cbForall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → cbForall₂ R as bs → cbForall₂ R (a :: as) (b :: bs)

/-! ## `checkBlockQ`'s run -/

end

/-! ## Liveness kept when the store grows -/

theorem CVLiveN.ext {st st' : Store} {cv : CValH} (hx : st.Ext st') (h : G2.CVLiveN st cv) : G2.CVLiveN st' cv :=
  ⟨h.1.ext hx, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

theorem ShapeLive.ext {st st' : Store} {p : BlockShape} (hx : st.Ext st') (h : G2.ShapeLive st p) :
    G2.ShapeLive st' p :=
  ⟨fun ms hms => ⟨CVLiveN.ext hx (h.1 ms hms).1, (h.1 ms hms).2.1.ext hx,
      fun c hc => CVLiveN.ext hx ((h.1 ms hms).2.2 c hc)⟩,
    Leaf.LiveL.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

end ConLecheX86.Prove.F11.Drv.CheckBlock
