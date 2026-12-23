-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Lit
public import ConLecheX86.M4a.EnvLink

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false

open ConLeche ConLecheX86.Model

/-- con-ron `denoteNList`: a name-handle list. -/
def denoteNList (st : Store) : List Handle → Option (List Name)
  | [] => some []
  | h :: hs =>
    match st.decodeN h, denoteNList st hs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- con-ron `denoteLList`: a level-handle list. -/
def denoteLList (st : Store) : List Handle → Option (List Level)
  | [] => some []
  | h :: hs =>
    match st.decodeL h, denoteLList st hs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- con-ron `denoteEList`: an expression-handle list. -/
def denoteEList (st : Store) : List Handle → Option (List Expr)
  | [] => some []
  | h :: hs =>
    match st.decodeE h, denoteEList st hs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- con-ron `denoteEArray`: an expression-handle array. -/
def denoteEArray (st : Store) (hs : Array Handle) : Option (Array Expr) :=
  match denoteEList st hs.toList with
  | some xs => some xs.toArray
  | none => none

/-- con-ron `denoteRules`: a recursor-rule list. -/
def denoteRules (st : Store) : List RecRuleH → Option (List RecRule)
  | [] => some []
  | r :: rs =>
    match st.decRule r, denoteRules st rs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- con-ron `denoteCIList`: a block's constants. -/
def denoteCIList (st : Store) : List CInfoH → Option (List ConstantInfo)
  | [] => some []
  | c :: cs =>
    match st.decCI c, denoteCIList st cs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- con-ron `denoteProjTableList`: projection tables. -/
def denoteProjTableList (st : Store) : List ProjTableH → Option (List ProjTable)
  | [] => some []
  | t :: ts =>
    match st.decPT t, denoteProjTableList st ts with
    | some x, some xs => some (x :: xs)
    | _, _ => none

theorem denoteNList_eq_mapM (st : Store) : ∀ hs : List Handle, denoteNList st hs = hs.mapM st.decodeN
  | [] => rfl
  | h :: hs => by
    simp only [denoteNList, List.mapM_cons, denoteNList_eq_mapM st hs]
    cases st.decodeN h <;> cases hs.mapM st.decodeN <;> rfl

theorem denoteLList_eq_mapM (st : Store) : ∀ hs : List Handle, denoteLList st hs = hs.mapM st.decodeL
  | [] => rfl
  | h :: hs => by
    simp only [denoteLList, List.mapM_cons, denoteLList_eq_mapM st hs]
    cases st.decodeL h <;> cases hs.mapM st.decodeL <;> rfl

theorem denoteEList_eq_mapM (st : Store) : ∀ hs : List Handle, denoteEList st hs = hs.mapM st.decodeE
  | [] => rfl
  | h :: hs => by
    simp only [denoteEList, List.mapM_cons, denoteEList_eq_mapM st hs]
    cases st.decodeE h <;> cases hs.mapM st.decodeE <;> rfl

theorem denoteRules_eq_mapM (st : Store) : ∀ rs : List RecRuleH, denoteRules st rs = rs.mapM st.decRule
  | [] => rfl
  | r :: rs => by
    simp only [denoteRules, List.mapM_cons, denoteRules_eq_mapM st rs]
    cases st.decRule r <;> cases rs.mapM st.decRule <;> rfl

theorem denoteCIList_eq_mapM (st : Store) : ∀ cs : List CInfoH, denoteCIList st cs = cs.mapM st.decCI
  | [] => rfl
  | c :: cs => by
    simp only [denoteCIList, List.mapM_cons, denoteCIList_eq_mapM st cs]
    cases st.decCI c <;> cases cs.mapM st.decCI <;> rfl

theorem denoteProjTableList_eq_mapM (st : Store) :
    ∀ ts : List ProjTableH, denoteProjTableList st ts = ts.mapM st.decPT
  | [] => rfl
  | t :: ts => by
    simp only [denoteProjTableList, List.mapM_cons, denoteProjTableList_eq_mapM st ts]
    cases st.decPT t <;> cases ts.mapM st.decPT <;> rfl

end ConLecheX86.Link.Ind
