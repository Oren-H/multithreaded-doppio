-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3a.Iota
public import ConLecheX86.M3k.Spec
public import ConLecheX86.M3k.Grow
public import ConLeche.Verify.EnvWF

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

def RunsA {α : Type} (P env : Env) (fe : EnvV) (s₀ : RState) (c : RM α) (Q : Store → α → Prop) :
    Prop :=
  ∀ r s', c s₀ = .ok (r, s') → KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ Q s'.store r

theorem _root_.ConLecheX86.Link.KOKL.asked {P env : Env} {fe : EnvV} {σ : RState} (h : KOKL P env fe σ) : KOKL P env fe σ.asked := h.hm _ rfl rfl

theorem RunsA.asks {α : Type} {P env : Env} {fe : EnvV} {s₀ : RState} {m : RM α} {Q : Store → α → Prop} (h : RunsA P env fe s₀.asked m Q) : RunsA P env fe s₀ (Model.asks m) Q := h

theorem RunsA.asksIf {α : Type} {P env : Env} {fe : EnvV} {s₀ : RState} {b : Bool} {m : RM α} {Q : Store → α → Prop} (h1 : RunsA P env fe s₀.asked m Q) (h2 : RunsA P env fe s₀ m Q) :
    RunsA P env fe s₀ (Model.asksIf b m) Q := by
  cases b
  · exact h2
  · exact h1

/-! ## Answer relations of the cone -/

/-- A list of handles decodes, pointwise, to a list of terms. -/
def DecL (st : Store) (hs : List Handle) (es : List Expr) : Prop := hs.map st.decodeE = es.map some

/-- Every term of the list is well scoped at `d`. -/
def AllWSc (d : Nat) (es : List Expr) : Prop := ∀ e ∈ es, Expr.WScoped d e

/-- An optional handle answer decodes to the optional term `oE`, well scoped at `d`. -/
def SimOE (d : Nat) (st : Store) (o : Option Handle) (oE : Option Expr) : Prop :=
  match o, oE with
  | none, none => True
  | some h, some e => st.decodeE h = some e ∧ Expr.WScoped d e
  | _, _ => False

/-- An optional level-handle answer decodes to the optional level `oL`. -/
def SimOL (st : Store) (o : Option Handle) (oL : Option Level) : Prop :=
  match o, oL with
  | none, none => True
  | some h, some l => st.decodeL h = some l
  | _, _ => False

end ConLecheX86.Link
