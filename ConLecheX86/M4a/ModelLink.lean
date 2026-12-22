module

public import ConLecheX86.M4a.Model
public import ConLecheX86.M4a.ArmsLink
public import ConLecheX86.M4a.Kind
public import ConLecheX86.M4a.EnvLink
public import ConLecheX86.M6.PinsLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- A default record (never the decode of a record of the state under `RecOk`). -/
def dummyDecl : Declaration := .axiomDecl ⟨.anonymous, [], .sort .zero⟩

structure BInv (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (σ : DS C) (P : Env) : Prop where
  kok : KOK P P (view σ) σ.core
  dec : σ.env.decode (C.store σ.core) = some P
  facts : Kept.Facts P
  /-- con-leche's `EnvWF` of the prefix (the core's reduction clauses take it; `checkDecl_envWF` keeps it) -/
  envWF : EnvWF P
  /-- the pin state's two inline handles decode to the anonymous name and the zero level (M6's `InlineOK`,
  from `bi_init`'s `WKOK`; kept as the store grows): what `pn_variant` builds with -/
  inl : InlineOK (C.store σ.core) σ.inl.1 σ.inl.2

/-- The boundary invariant does not read the pin state (only its inline handles). -/
theorem BInv.withPst {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop} {σ : DS C} {P : Env}
    (h : BInv C KOK σ P) {p : Pins.PinSt} : BInv C KOK { σ with pst := p } P :=
  ⟨h.kok, h.dec, h.facts, h.envWF, h.inl⟩

/-- **An arm's link** (the form of `KindLinks`' fields on the working model's state): from the boundary
invariant at `P`, a pin list without a string literal, a record decoding to `d`, an accepted run of the arm, the passed reserved-names check
and the passed D2 check, the state after is at a boundary of the pure step's result, the pins and the
well-known names are kept, the store only grows, and con-leche's pure `checkDeclKind` accepts with that
result. -/
def ArmOK (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (arm : AM C Unit) (x : DeclH) : Prop :=
  ∀ {σ σ' : DS C} {P : Env} {d : Declaration},
    BInv C KOK σ P → PinsNoStr σ.pins → (C.store σ.core).decD x = some d → arm σ = .ok ((), σ') →
    basisNamesOk d = true → Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true →
      ∃ P', BInv C KOK σ' P' ∧ σ'.pins = σ.pins ∧ σ'.wk = σ.wk ∧
        (C.store σ.core).Ext (C.store σ'.core) ∧
        checkDeclKind (pureOps .verified) σ.pins P d = .ok P'

variable (C) (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit)
  (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH))

/-- **The views of the working model's state.** -/
def theViews (KOK : Env → Env → EnvV → C.CS → Prop) : Views (theParts C K indArm front) where
  envOf σ := (σ.env.decode (C.store σ.core)).getD Env.empty
  declOf σ x := ((C.store σ.core).decD x).getD dummyDecl
  pinsOf σ := σ.pins
  RecOk σ x := ((C.store σ.core).decD x).isSome
  Inv σ := ∃ P, BInv C KOK σ P

/-- **The front's link** (M5 + front + M6: L-PARSE, L-PREP, L-PINS, L-BI): `Links.front` at the views. -/
def FrontOK (KOK : Env → Env → EnvV → C.CS → Prop) : Prop :=
  ∀ {b pb : ByteArray} {σ₀ : DS C} {rs : List DeclH}, front b pb = .ok (σ₀, rs) →
    (theViews C K indArm front KOK).Inv σ₀ ∧ (theViews C K indArm front KOK).envOf σ₀ = Env.empty ∧
    (∀ x ∈ rs, (theViews C K indArm front KOK).RecOk σ₀ x) ∧
    ∃ (r : Frontend.ParseResultD) (pre : Frontend.PreludeIx),
      Frontend.parseChunks [b] = .ok r ∧
      rs.map ((theViews C K indArm front KOK).declOf σ₀) = (Frontend.preparePrelude pre r.decls).toList

/-- **The inductive arm's link**. -/
def IndOK (KOK : Env → Env → EnvV → C.CS → Prop) : Prop :=
  ∀ (b : List CInfoH) (nP : Nat), ArmOK C KOK (indArm b nP) (.indDecl b nP)

/-- The tag on handles is the decode's kind. -/
theorem kindH_decD {st : Store} {x : DeclH} {d : Declaration} (h : st.decD x = some d) :
    x.kindH = d.recKind := by
  cases x <;> simp only [Store.decD, bind, Option.bind] at h <;> split at h <;> simp_all <;>
    first
    | (split at h <;> simp_all; cases h; rfl)
    | (cases h; rfl)

end ConLecheX86.Link
