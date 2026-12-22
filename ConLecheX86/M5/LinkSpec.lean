module

public import ConLecheX86.M5.Parse
public import ConLecheX86.M1.Link
public import ConLeche.Verify.Frontend.Lines
public import ConLeche.Verify.Frontend.Chunks
public import ConLeche.Verify.Frontend.ApplyLine

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

/-! ## The relation -/

/-- An id map decodes to con-leche's stream-index table: every index holds the decode of its handle,
and nothing is bound outside the map. -/
def TblRel {α : Type} (dec : Handle → Option α) (a : Array Handle) (t : IdTable α) : Prop :=
  ∀ i, t.get? i = (a[i]?).bind dec

/-- Every handle of a map decodes. -/
def AllDec {α : Type} (dec : Handle → Option α) (a : Array Handle) : Prop :=
  ∀ h ∈ a, (dec h).isSome

/-- **The model's parse state stands for con-leche's.** -/
structure Rel (p : PState) (s : StateD) : Prop where
  wf : p.st.WF
  names : TblRel p.st.decodeN p.names s.names
  namesDec : AllDec p.st.decodeN p.names
  levels : TblRel p.st.decodeL p.levels s.levels
  levelsDec : AllDec p.st.decodeL p.levels
  exprs : TblRel p.st.decodeE p.exprs s.exprs
  exprsDec : AllDec p.st.decodeE p.exprs
  decls : p.decls.toList.mapM p.st.decD = some s.decls.toList

/-! ## The statements of the parts -/

/-- The relation survives a growth of the store (the decodes are kept: M1's `decode*_ext`). -/
def RelExt : Prop :=
  ∀ (p : PState) (s : StateD) (st' : Store), Rel p s → st'.WF → p.st ≤ st' → Rel { p with st := st' } s

/-- The start state stands for con-leche's initial state. -/
def StartLink : Prop :=
  ∀ (st : Store) (p : PState), st.WF → startM st = .ok p → Rel p StateD.init ∧ st ≤ p.st

/-- A name line. -/
def NameLink : Prop :=
  ∀ (p p' : PState) (s : StateD) (i : Nat) (r : NameRec), Rel p s → nameEntry p i r = .ok p' →
    ∃ s', parseNameEntryD s i r = .ok s' ∧ Rel p' s' ∧ p.st ≤ p'.st

/-- A level line. -/
def LevelLink : Prop :=
  ∀ (p p' : PState) (s : StateD) (i : Nat) (r : LevelRec), Rel p s → levelEntry p i r = .ok p' →
    ∃ s', parseLevelEntryD s i r = .ok s' ∧ Rel p' s' ∧ p.st ≤ p'.st

/-- An expression line. -/
def ExprLink : Prop :=
  ∀ (p p' : PState) (s : StateD) (i : Nat) (r : ExprRec), Rel p s → exprEntry p i r = .ok p' →
    ∃ s', parseExprEntryD s i r = .ok s' ∧ Rel p' s' ∧ p.st ≤ p'.st

/-- A declaration's common data. -/
def CvLink : Prop :=
  ∀ (p : PState) (s : StateD) (c : CVRec) (cv : CValH), Rel p s → cvH p c = .ok cv →
    ∃ x, cvOfF s.name s.level s.expr c = .ok x ∧ p.st.decCV cv = some x

/-- A declaration line of one kind: what `declOfH` makes decodes to what con-leche's `declOfF` makes
(the store is not changed by either). -/
def DeclLinkAt (d : DeclRec) : Prop :=
  ∀ (p : PState) (s : StateD) (dh : DeclH), Rel p s → declOfH p d = .ok dh →
    ∃ x, declOfF s.name s.level s.expr d = .ok (.inl x) ∧ p.st.decD dh = some x

/-- Every declaration kind but the inductive block. -/
def DeclLinkSimple : Prop :=
  ∀ d : DeclRec, (∀ tys cts rcs, d ≠ .ind tys cts rcs) → DeclLinkAt d

/-- The inductive block. -/
def DeclLinkInd : Prop :=
  ∀ tys cts rcs, DeclLinkAt (.ind tys cts rcs)

end ConLecheX86.Link.Parse
