-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M4a.TopLink

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

inductive RecKind where
  | defnK
  | thmK
  | opaqueK
  | axiomK
  | quotK
  | indK
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a con-leche record. -/
def _root_.ConLeche.Declaration.recKind : Declaration → RecKind
  | .defnDecl .. => .defnK
  | .thmDecl .. => .thmK
  | .opaqueDecl .. => .opaqueK
  | .axiomDecl .. => .axiomK
  | .quotDecl .. => .quotK
  | .indDecl .. => .indK

/-- **The kind arms** over a state `St` and records `Rec`: the tag read, and one function per kind. -/
structure KindParts (St Rec : Type) where
  kindOf : St → Rec → RecKind
  defnArm : Rec → WM St Unit
  thmArm : Rec → WM St Unit
  opaqueArm : Rec → WM St Unit
  axiomArm : Rec → WM St Unit
  quotArm : Rec → WM St Unit
  indArm : Rec → WM St Unit

def KindParts.kind {St Rec : Type} (K : KindParts St Rec) (r : Rec) : WM St Unit := fun σ =>
  match K.kindOf σ r with
  | .defnK => K.defnArm r σ
  | .thmK => K.thmArm r σ
  | .opaqueK => K.opaqueArm r σ
  | .axiomK => K.axiomArm r σ
  | .quotK => K.quotArm r σ
  | .indK => K.indArm r σ

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P : Parts} {V : Views P}

/-- The conclusion every arm's link gives (the field `kind` of `Links`, after the arm ran). -/
def ArmPost (V : Views P) (σ σ' : P.St) (d : Declaration) : Prop :=
  V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧
    checkDeclKind (pureOps .verified) (V.pinsOf σ) (V.envOf σ) d = .ok (V.envOf σ')

structure KindLinks (P : Parts) (V : Views P) (K : KindParts P.St P.Rec) : Prop where
  /-- The tag: the kind read on handles is the decode's kind. -/
  tag : ∀ {σ : P.St} {x : P.Rec}, V.Inv σ → V.RecOk σ x → K.kindOf σ x = (V.declOf σ x).recKind
  /-- Definition arm (M4a). -/
  defnLink : ∀ {σ σ' : P.St} {x : P.Rec} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → V.declOf σ x = .defnDecl cv value hint →
    K.defnArm x σ = .ok ((), σ') → P.basisOk σ x = some true →
    P.factsOk σ σ' x = true → ArmPost V σ σ' (.defnDecl cv value hint)
  /-- Theorem arm (M4a). -/
  thmLink : ∀ {σ σ' : P.St} {x : P.Rec} {cv : ConstantVal} {value : Expr},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → V.declOf σ x = .thmDecl cv value →
    K.thmArm x σ = .ok ((), σ') → P.basisOk σ x = some true →
    P.factsOk σ σ' x = true → ArmPost V σ σ' (.thmDecl cv value)
  /-- Opaque arm (M4a). -/
  opaqueLink : ∀ {σ σ' : P.St} {x : P.Rec} {cv : ConstantVal} {value : Expr},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → V.declOf σ x = .opaqueDecl cv value →
    K.opaqueArm x σ = .ok ((), σ') → P.basisOk σ x = some true →
    P.factsOk σ σ' x = true → ArmPost V σ σ' (.opaqueDecl cv value)
  /-- Axiom arm (M4a), `Quot.sound` included. -/
  axiomLink : ∀ {σ σ' : P.St} {x : P.Rec} {cv : ConstantVal},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → V.declOf σ x = .axiomDecl cv →
    K.axiomArm x σ = .ok ((), σ') → P.basisOk σ x = some true →
    P.factsOk σ σ' x = true → ArmPost V σ σ' (.axiomDecl cv)
  /-- Quotient arm (M4a). -/
  quotLink : ∀ {σ σ' : P.St} {x : P.Rec} {k : QuotKind} {cv : ConstantVal},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → V.declOf σ x = .quotDecl k cv →
    K.quotArm x σ = .ok ((), σ') → P.basisOk σ x = some true →
    P.factsOk σ σ' x = true → ArmPost V σ σ' (.quotDecl k cv)
  /-- Inductive block arm. -/
  indLink : ∀ {σ σ' : P.St} {x : P.Rec} {block : List ConstantInfo} {nP : Nat},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → V.declOf σ x = .indDecl block nP →
    K.indArm x σ = .ok ((), σ') → P.basisOk σ x = some true →
    P.factsOk σ σ' x = true → ArmPost V σ σ' (.indDecl block nP)

/-- **The dispatch's composition**: the per-kind links give the field `kind` of the top's `Links` for the
part `kind := K.kind`. -/
theorem kindLinks_kind {K : KindParts P.St P.Rec} (hK : P.kind = K.kind) (KL : KindLinks P V K)
    {σ σ' : P.St} {x : P.Rec} (hI : V.Inv σ) (hp : PinsNoStr (V.pinsOf σ)) (hx : V.RecOk σ x)
    (h : P.kind x σ = .ok ((), σ'))
    (hb : P.basisOk σ x = some true) (hf : P.factsOk σ σ' x = true) :
    V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧
      checkDeclKind (pureOps .verified) (V.pinsOf σ) (V.envOf σ) (V.declOf σ x) = .ok (V.envOf σ') := by
  rw [hK] at h
  unfold KindParts.kind at h
  have htag := KL.tag hI hx
  cases hd : V.declOf σ x with
  | defnDecl cv value hint =>
    rw [htag, hd] at h; exact KL.defnLink hI hp hx hd h hb hf
  | thmDecl cv value =>
    rw [htag, hd] at h; exact KL.thmLink hI hp hx hd h hb hf
  | opaqueDecl cv value =>
    rw [htag, hd] at h; exact KL.opaqueLink hI hp hx hd h hb hf
  | axiomDecl cv =>
    rw [htag, hd] at h; exact KL.axiomLink hI hp hx hd h hb hf
  | quotDecl k cv =>
    rw [htag, hd] at h; exact KL.quotLink hI hp hx hd h hb hf
  | indDecl block nP =>
    rw [htag, hd] at h; exact KL.indLink hI hp hx hd h hb hf

/-- **The top's links from the per-kind links**: `front`, the two gates, `basis`, `frame` as they are, `kind` from the six
arms and the tag. -/
theorem links_of_kindLinks {K : KindParts P.St P.Rec} (hK : P.kind = K.kind) (KL : KindLinks P V K)
    (hfront : ∀ {b pb : ByteArray} {σ₀ : P.St} {rs : List P.Rec},
      P.front b pb = .ok (σ₀, rs) →
        V.Inv σ₀ ∧ V.envOf σ₀ = Env.empty ∧ (∀ x ∈ rs, V.RecOk σ₀ x) ∧
        ∃ (r : Frontend.ParseResultD) (pre : Frontend.PreludeIx),
          Frontend.parseChunks [b] = .ok r ∧
          rs.map (V.declOf σ₀) = (Frontend.preparePrelude pre r.decls).toList)
    (hgateB : ∀ {σ σ' : P.St} {x : P.Rec},
      V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → P.gateBefore x σ = .ok ((), σ') →
        V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧ V.envOf σ' = V.envOf σ ∧
        (∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y) ∧
        (declStoresString (V.declOf σ x) = true →
          checkStrCertPin (pureOps .verified) (V.pinsOf σ) (V.envOf σ) = .ok ()))
    (hgateA : ∀ {σ : P.St} {x : P.Rec},
      V.Inv σ → V.RecOk σ x → P.gateAfter σ x = none →
        declStoresString (V.declOf σ x) = true → strGateOk (V.envOf σ) = true)
    (hbasis : ∀ {σ : P.St} {x : P.Rec},
      V.Inv σ → V.RecOk σ x → ∀ {b : Bool}, P.basisOk σ x = some b → b = basisNamesOk (V.declOf σ x))
    (hframe : ∀ {σ σ' : P.St} {x : P.Rec},
      V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → P.kind x σ = .ok ((), σ') → P.basisOk σ x = some true →
        P.factsOk σ σ' x = true →
        ∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y) :
    Links P V :=
  ⟨hfront, hgateB, hgateA, fun hI hp hx h hb hf => kindLinks_kind hK KL hI hp hx h hb hf, hbasis, hframe⟩

end ConLecheX86.Link
