module

public import ConLecheX86.M4a.ModelLink
public import ConLecheX86.Hand.Model.ResolveMark

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

variable (C) (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit)
  (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH))

/-- **The views of the working model's state.** -/
def theViewsR (KOK : Env → Env → EnvV → C.CS → Prop) : Views (thePartsR C K indArm front) where
  envOf σ := (σ.env.decode (C.store σ.core)).getD Env.empty
  declOf σ x := ((C.store σ.core).decD x).getD dummyDecl
  pinsOf σ := σ.pins
  RecOk σ x := ((C.store σ.core).decD x).isSome
  Inv σ := ∃ P, BInv C KOK σ P

/-- **The front's link** (M5 + front + M6: L-PARSE, L-PREP, L-PINS, L-BI): `Links.front` at the views. -/
def FrontOKR (KOK : Env → Env → EnvV → C.CS → Prop) : Prop :=
  ∀ {b pb : ByteArray} {σ₀ : DS C} {rs : List DeclH}, front b pb = .ok (σ₀, rs) →
    (theViewsR C K indArm front KOK).Inv σ₀ ∧ (theViewsR C K indArm front KOK).envOf σ₀ = Env.empty ∧
    (∀ x ∈ rs, (theViewsR C K indArm front KOK).RecOk σ₀ x) ∧
    ∃ (r : Frontend.ParseResultD) (pre : Frontend.PreludeIx),
      Frontend.parseChunks [b] = .ok r ∧
      rs.map ((theViewsR C K indArm front KOK).declOf σ₀) = (Frontend.preparePrelude pre r.decls).toList

end ConLecheX86.Link
