module

public import ConLecheX86.M4a.Top
public import ConLecheX86.M4a.NoStr
public import ConLeche.Verify.Cached.PureRun
public import ConLeche.Verify.CheckDeclInv
public import ConLecheX86.Check.Pure

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-- What the parts' states and records denote (see the module doc). -/
structure Views (P : Parts) where
  envOf : P.St → Env
  declOf : P.St → P.Rec → Declaration
  pinsOf : P.St → List NatOpPinSet
  RecOk : P.St → P.Rec → Prop
  Inv : P.St → Prop

structure Links (P : Parts) (V : Views P) : Prop where
  front : ∀ {b pb : ByteArray} {σ₀ : P.St} {rs : List P.Rec},
    P.front b pb = .ok (σ₀, rs) →
      V.Inv σ₀ ∧ V.envOf σ₀ = Env.empty ∧ (∀ x ∈ rs, V.RecOk σ₀ x) ∧
      ∃ (r : Frontend.ParseResultD) (pre : Frontend.PreludeIx),
        Frontend.parseChunks [b] = .ok r ∧
        rs.map (V.declOf σ₀) = (Frontend.preparePrelude pre r.decls).toList
  gateBefore : ∀ {σ σ' : P.St} {x : P.Rec},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → P.gateBefore x σ = .ok ((), σ') →
      V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧ V.envOf σ' = V.envOf σ ∧
      (∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y) ∧
      (declStoresString (V.declOf σ x) = true →
        checkStrCertPin (pureOps .verified) (V.pinsOf σ) (V.envOf σ) = .ok ())
  gateAfter : ∀ {σ : P.St} {x : P.Rec},
    V.Inv σ → V.RecOk σ x → P.gateAfter σ x = none →
      declStoresString (V.declOf σ x) = true → strGateOk (V.envOf σ) = true
  kind : ∀ {σ σ' : P.St} {x : P.Rec},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → P.kind x σ = .ok ((), σ') → P.basisOk σ x = some true →
      P.factsOk σ σ' x = true →
      V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧
      checkDeclKind (pureOps .verified) (V.pinsOf σ) (V.envOf σ) (V.declOf σ x) = .ok (V.envOf σ')
  basis : ∀ {σ : P.St} {x : P.Rec},
    V.Inv σ → V.RecOk σ x → ∀ {b : Bool}, P.basisOk σ x = some b → b = basisNamesOk (V.declOf σ x)
  frame : ∀ {σ σ' : P.St} {x : P.Rec},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → P.kind x σ = .ok ((), σ') → P.basisOk σ x = some true →
      P.factsOk σ σ' x = true →
      ∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y

variable {P : Parts} {V : Views P}

/-! ## The pure side: a run from the empty environment is an accept of the pure fold -/

/-- **A pure run is an accepting `foldlM`** (the converse of con-leche's `PureRun.of_foldlM`). -/
theorem _root_.ConLeche.PureRun.foldlM {pins : List NatOpPinSet} {ds : List Declaration} {E E' : Env}
    (h : PureRun pins ds E E') :
    ds.foldlM (checkDecl .verified (pureOps .verified) pins) E = .ok E' := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.foldlM, Bind.bind, Except.bind, hd]
    exact ih

/-- **A pure run from the empty environment is an accept of `checkDeclsPure`.** -/
theorem _root_.ConLeche.PureRun.checkDeclsPure {pins : List NatOpPinSet} {ds : List Declaration}
    {E' : Env} (h : PureRun pins ds Env.empty E') :
    checkDeclsPure .verified (pureOps .verified) pins ds = .ok E' :=
  PureRun.foldlM h

/-! ## The model side: one record, then the fold -/

theorem declStep_link (L : Links P V) {σ σ' : P.St} {x : P.Rec}
    (hI : V.Inv σ) (hp : PinsNoStr (V.pinsOf σ)) (hx : V.RecOk σ x) (h : declStep P x σ = .ok ((), σ')) :
    checkDecl .verified (pureOps .verified) (V.pinsOf σ) (V.envOf σ) (V.declOf σ x) = .ok (V.envOf σ') ∧
      V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧
      ∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y := by
  obtain ⟨σ₁, hg, hk, ha, hb, hf⟩ := declStep_inv h
  obtain ⟨hI₁, hp₁, he₁, hfr₁, hcert⟩ := L.gateBefore hI hp hx hg
  obtain ⟨hx₁, hd₁⟩ := hfr₁ x hx
  have hpn₁ : PinsNoStr (V.pinsOf σ₁) := by rw [hp₁]; exact hp
  obtain ⟨hI', hp', hkind⟩ := L.kind hI₁ hpn₁ hx₁ hk hb hf
  have hfr := L.frame hI₁ hpn₁ hx₁ hk hb hf
  obtain ⟨hx', hd'⟩ := hfr x hx₁
  rw [hp₁, he₁, hd₁] at hkind
  refine ⟨checkDecl_of_kind hkind ?_ fun hs => ⟨hcert hs, ?_⟩, hI', hp'.trans hp₁, fun y hy => ?_⟩
  · rw [← hd₁, ← L.basis hI₁ hx₁ hb]
  · exact L.gateAfter hI' hx' ha (by rw [hd', hd₁]; exact hs)
  · obtain ⟨hy₁, hdy₁⟩ := hfr₁ y hy
    obtain ⟨hy', hdy'⟩ := hfr y hy₁
    exact ⟨hy', hdy'.trans hdy₁⟩

/-- **An accepted fold is a pure run** from the state's environment over the decoded records, at the
state's pins. -/
theorem fold_pureRun (L : Links P V) :
    ∀ {rs : List P.Rec} {σ σ' : P.St} {u : Unit},
      V.Inv σ → PinsNoStr (V.pinsOf σ) → (∀ x ∈ rs, V.RecOk σ x) → fold P rs σ = .ok (u, σ') →
      PureRun (V.pinsOf σ) (rs.map (V.declOf σ)) (V.envOf σ) (V.envOf σ')
  | [], σ, σ', u, _, _, _, h => by
    obtain rfl : σ = σ' := (Prod.mk.inj (Except.ok.inj h)).2
    exact .nil _
  | x :: rs, σ, σ', u, hI, hp, hrs, h => by
    unfold fold at h
    split at h
    · next σ₁ hs =>
      have hx : V.RecOk σ x := hrs x (List.mem_cons_self ..)
      obtain ⟨hF, hI₁, hpins, hfr⟩ := declStep_link L hI hp hx hs
      have hrs₁ : ∀ y ∈ rs, V.RecOk σ₁ y := fun y hy =>
        (hfr y (hrs y (List.mem_cons_of_mem _ hy))).1
      have hmap : rs.map (V.declOf σ₁) = rs.map (V.declOf σ) :=
        List.map_congr_left fun y hy => (hfr y (hrs y (List.mem_cons_of_mem _ hy))).2
      have hrest := fold_pureRun L hI₁ (by rw [hpins]; exact hp) hrs₁ h
      rw [hpins, hmap] at hrest
      exact .cons hF hrest
    · exact nomatch h

/-- **THE TOP COMPOSITION**: if the
working model over parts with links `L` answers `accept` on the input `b` and the pin buffer `pb`, then
con-leche parses `[b]` and its pure fold accepts the parsed records prepared with some prelude, at some pin
list. -/
theorem checkWith_accept (L : Links P V) {b pb : ByteArray}
    (hp : ∀ {σ₀ : P.St} {rs : List P.Rec}, P.front b pb = .ok (σ₀, rs) → PinsNoStr (V.pinsOf σ₀))
    (h : checkWith P b pb = .accept) :
    ∃ (pins : List NatOpPinSet) (pre : Frontend.PreludeIx) (r : Frontend.ParseResultD) (env : Env),
      Frontend.parseChunks [b] = .ok r ∧
      checkDeclsPure .verified (pureOps .verified) pins (Frontend.preparePrelude pre r.decls).toList
        = .ok env := by
  unfold checkWith at h
  split at h
  · next e _ => exact absurd h (Answer.ofExit_ne_accept e)
  · next σ₀ rs hfront =>
    split at h
    · next v hfold =>
      obtain ⟨hI, henv, hrs, r, pre, hparse, hprep⟩ := L.front hfront
      have hrun := fold_pureRun L hI (hp hfront) hrs hfold
      rw [hprep, henv] at hrun
      exact ⟨V.pinsOf σ₀, pre, r, _, hparse, PureRun.checkDeclsPure hrun⟩
    · next e _ => exact absurd h (Answer.ofExit_ne_accept e)

/-- **THE TOP THEOREM over the parts**, in the statement's own words: an `accept` of the working model
over parts with links `L` is `ConLecheX86.Check.PureAccepts b`. -/
theorem checkWith_pureAccepts (L : Links P V) {b pb : ByteArray}
    (hp : ∀ {σ₀ : P.St} {rs : List P.Rec}, P.front b pb = .ok (σ₀, rs) → PinsNoStr (V.pinsOf σ₀))
    (h : checkWith P b pb = .accept) :
    ConLecheX86.Check.PureAccepts b := by
  obtain ⟨pins, pre, r, env, hparse, hpure⟩ := checkWith_accept L hp h
  exact ⟨pins, pre, r, env, hparse, hpure⟩

end ConLecheX86.Link
