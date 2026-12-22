module

public import ConLecheX86.M1.LinkBase
public import ConLecheX86.M4a.Env
public import ConLecheX86.M2.Resolves
public import ConLeche.Cached.CoreC

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Store

/-- A list of expression handles, pointwise. -/
def decodeList (st : Store) (hs : List Handle) : Option (List Expr) := hs.mapM st.decodeE

/-- **The R bit's invariant at an environment**: a set bit means the node denotes an
expression whose constants resolve there. -/
def ResOK (env : Env) (st : Store) : Prop :=
  ∀ h, st.resBit h = true → ∃ e, st.decodeE h = some e ∧ ResT env e

/-- whnf's easy cases
read off the node's kind. -/
def isWhnfEasy (st : Store) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.sort _) | some (.fvar ..) | some (.forallE ..) | some (.natLit _)
  | some (.strLit _) => true
  | _ => false

/-- The easy test on the node is the easy test on its decode. -/
theorem isWhnfEasy_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e)
    (he : st.isWhnfEasy h = true) : Cached.whnfEasy e = true := by
  unfold isWhnfEasy at he
  cases e with
  | sort _ | fvar _ _ | forallE _ _ | lit _ => rfl
  | bvar _ => rw [Link.decodeE_bvar_inv hd] at he; cases he
  | const _ _ =>
    obtain ⟨_, _, hv, -⟩ := Link.decodeE_const_inv hd; rw [hv] at he; cases he
  | app _ _ =>
    obtain ⟨_, _, hv, -⟩ := Link.decodeE_app_inv hd; rw [hv] at he; cases he
  | lam _ _ =>
    obtain ⟨_, _, hv, -⟩ := Link.decodeE_lam_inv hd; rw [hv] at he; cases he
  | letE _ _ _ =>
    obtain ⟨_, _, _, hv, -⟩ := Link.decodeE_letE_inv hd; rw [hv] at he; cases he
  | proj _ _ _ =>
    obtain ⟨_, _, hv, -⟩ := Link.decodeE_proj_inv hd; rw [hv] at he; cases he

end Store

end ConLecheX86.Model
