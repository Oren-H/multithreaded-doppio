module

public import ConLecheX86.M4a.Arms
public import ConLecheX86.M4a.TopLink
public import ConLecheX86.M2.FactsH

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The kind of a record on handles. -/
def DeclH.kindH : DeclH → RecKind
  | .defnDecl .. => .defnK
  | .thmDecl .. => .thmK
  | .opaqueDecl .. => .opaqueK
  | .axiomDecl .. => .axiomK
  | .quotDecl .. => .quotK
  | .indDecl .. => .indK

variable (C : CoreI) (K : ColdI C)

/-- **The dispatch by kind** (`checkDeclKindC`'s `match`); a record of another kind than the arm's never
reaches it (the tag selects the arm), and would give up. -/
def kindPartsH (indArm : List CInfoH → Nat → AM C Unit) : KindParts (DS C) DeclH where
  kindOf _ r := r.kindH
  defnArm r := match r with
    | .defnDecl cv v h => Arms.defnM C K cv v h
    | _ => fun _ => .error .exhausted
  thmArm r := match r with
    | .thmDecl cv v => Arms.thmM C K cv v
    | _ => fun _ => .error .exhausted
  opaqueArm r := match r with
    | .opaqueDecl cv v => Arms.opaqueM C K cv v
    | _ => fun _ => .error .exhausted
  axiomArm r := match r with
    | .axiomDecl cv => Arms.axiomM C K cv
    | _ => fun _ => .error .exhausted
  quotArm r := match r with
    | .quotDecl k cv => Arms.quotM C K k cv
    | _ => fun _ => .error .exhausted
  indArm r := match r with
    | .indDecl b nP => indArm b nP
    | _ => fun _ => .error .exhausted

/-- **The working model's parts** (the front and the inductive arm as parameters). -/
def theParts (indArm : List CInfoH → Nat → AM C Unit)
    (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)) : Parts where
  St := DS C
  Rec := DeclH
  front := front
  basisOk σ r := K.basisNamesOkH (C.store σ.core) r
  gateBefore r := fun σ =>
    Arms.pinC C (K.strGateBeforeH σ.pins σ.pst σ.inl σ.wk (EnvV.ofT σ.env σ.wk) r) σ
  kind := (kindPartsH C K indArm).kind
  gateAfter σ r := K.strGateAfterH (C.store σ.core) (EnvV.ofT σ.env σ.wk) r
  factsOk σ σ' _ := Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk

end ConLecheX86.Model
