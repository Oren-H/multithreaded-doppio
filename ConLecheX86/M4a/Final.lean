module

public import ConLecheX86.M4a.ArmLinks

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

variable (C) (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit)
  (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH))

/-! ## The composition -/

/-- An arm's link at the views is the `KindLinks` field's conclusion. -/
theorem armPost_of_armOK {arm : AM C Unit} {x : DeclH} (hA : ArmOK C KOK arm x)
    {σ σ' : DS C} (hI : (theViews C K indArm front KOK).Inv σ) (hp : PinsNoStr σ.pins)
    (hx : (theViews C K indArm front KOK).RecOk σ x) (h : arm σ = .ok ((), σ'))
    (hb : (theParts C K indArm front).basisOk σ x = some true)
    (hf : (theParts C K indArm front).factsOk σ σ' x = true) (hK : ColdSpec C KOK K)
    (hC : CoreSpec C KOK) :
    ArmPost (theViews C K indArm front KOK) σ σ' ((theViews C K indArm front KOK).declOf σ x) := by
  obtain ⟨P, hB⟩ := hI
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
  have hbd : basisNamesOk d = true :=
    (hK.basisNamesOkH (hC.wf hB.kok) hd hb).symm
  obtain ⟨P', hB', hpins, -, -, hkind⟩ := hA hB hp hd h hbd hf
  have hdecl : (theViews C K indArm front KOK).declOf σ x = d := by
    simp only [theViews, hd, Option.getD_some]
  have henv : (theViews C K indArm front KOK).envOf σ = P := by
    simp only [theViews, hB.dec, Option.getD_some]
  have henv' : (theViews C K indArm front KOK).envOf σ' = P' := by
    simp only [theViews, hB'.dec, Option.getD_some]
  refine ⟨⟨P', hB'⟩, hpins, ?_⟩
  rw [hdecl, henv, henv']
  exact hkind

/-- **The per-kind links of the working model** from the arms' links and M4b's. -/
theorem theKindLinks (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K)
    (hInd : IndOK C indArm KOK) :
    KindLinks (theParts C K indArm front) (theViews C K indArm front KOK) (kindPartsH C K indArm) where
  tag := fun {σ x} _ hx => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    show x.kindH = (((C.store σ.core).decD x).getD dummyDecl).recKind
    rw [hd, Option.getD_some]; exact kindH_decD hd
  defnLink := fun {σ σ' x} _ _ _ hI hp hx hd h hb hf => by
    cases x with
    | defnDecl cv v hint =>
      rw [← hd]
      exact armPost_of_armOK C K indArm front (defnM_link C K hC hK) hI hp hx h hb hf hK hC
    | _ => exact nomatch h
  thmLink := fun {σ σ' x} _ _ hI hp hx hd h hb hf => by
    cases x with
    | thmDecl cv v =>
      rw [← hd]
      exact armPost_of_armOK C K indArm front (thmM_link C K hC hK) hI hp hx h hb hf hK hC
    | _ => exact nomatch h
  opaqueLink := fun {σ σ' x} _ _ hI hp hx hd h hb hf => by
    cases x with
    | opaqueDecl cv v =>
      rw [← hd]
      exact armPost_of_armOK C K indArm front (opaqueM_link C K hC hK) hI hp hx h hb hf hK hC
    | _ => exact nomatch h
  axiomLink := fun {σ σ' x} _ hI hp hx hd h hb hf => by
    cases x with
    | axiomDecl cv =>
      rw [← hd]
      exact armPost_of_armOK C K indArm front (axiomM_link C K hC hK) hI hp hx h hb hf hK hC
    | _ => exact nomatch h
  quotLink := fun {σ σ' x} _ _ hI hp hx hd h hb hf => by
    cases x with
    | quotDecl k cv =>
      rw [← hd]
      exact armPost_of_armOK C K indArm front (quotM_link C K hC hK) hI hp hx h hb hf hK hC
    | _ => exact nomatch h
  indLink := fun {σ σ' x} _ _ hI hp hx hd h hb hf => by
    cases x with
    | indDecl b nP =>
      rw [← hd]
      exact armPost_of_armOK C K indArm front (hInd b nP) hI hp hx h hb hf hK hC
    | _ => exact nomatch h

theorem gateBefore_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {σ σ' : DS C} {x : DeclH}
    (hI : (theViews C K indArm front KOK).Inv σ) (hp : PinsNoStr σ.pins)
    (hx : (theViews C K indArm front KOK).RecOk σ x)
    (h : (theParts C K indArm front).gateBefore x σ = .ok ((), σ')) :
    (theViews C K indArm front KOK).Inv σ' ∧
      (theViews C K indArm front KOK).pinsOf σ' = (theViews C K indArm front KOK).pinsOf σ ∧
      (theViews C K indArm front KOK).envOf σ' = (theViews C K indArm front KOK).envOf σ ∧
      (∀ y, (theViews C K indArm front KOK).RecOk σ y → (theViews C K indArm front KOK).RecOk σ' y ∧
        (theViews C K indArm front KOK).declOf σ' y = (theViews C K indArm front KOK).declOf σ y) ∧
      (declStoresString ((theViews C K indArm front KOK).declOf σ x) = true →
        checkStrCertPin (pureOps .verified) ((theViews C K indArm front KOK).pinsOf σ)
          ((theViews C K indArm front KOK).envOf σ) = .ok ()) := by
  obtain ⟨P, hB⟩ := hI
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨p, c', hrun, rfl⟩ := pinC_ok h
  obtain ⟨hk', hx', hcert⟩ := hK.strGateBeforeH hB.envWF hB.kok hB.inl hd hp hrun
  have hdec' : σ.env.decode (C.store c') = some P := EnvT.decode_ext hx' hB.dec
  refine ⟨⟨P, ⟨hk', hdec', hB.facts, hB.envWF, hB.inl.ext hx'⟩⟩, rfl, ?_, fun y hy => ?_, ?_⟩
  · simp only [theViews, hdec', hB.dec]
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hy
    have he' := Kept.decD_ext hx' he
    exact ⟨by simp only [theViews, he', Option.isSome_some], by simp only [theViews, he, he']⟩
  · simp only [theViews, hd, hB.dec, Option.getD_some]
    exact hcert

/-- **THE TOP THEOREM of the working model's declaration level**: over any core `C` meeting M3's link
(`CoreSpec`), cold checks meeting their links (`ColdSpec`), an inductive arm meeting M4b's link (`IndOK`) and
a front meeting its link (`FrontOK`), an `accept` of the working model on the input `b` and the pin
buffer `pb` is `ConLecheX86.Check.PureAccepts b`. -/
theorem theParts_pureAccepts (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K)
    (hInd : IndOK C indArm KOK) (hFront : FrontOK C K indArm front KOK) {b pb : ByteArray}
    (h : checkWith (theParts C K indArm front) b pb = .accept)
    (hpins : ∀ {σ₀ : DS C} {rs : List DeclH}, front b pb = .ok (σ₀, rs) → PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b := by
  refine checkWith_pureAccepts (V := theViews C K indArm front KOK) ?_ hpins h
  refine links_of_kindLinks (K := kindPartsH C K indArm) rfl (theKindLinks C K indArm front hC hK hInd)
    hFront ?_ ?_ ?_ ?_
  · exact fun hI hp hx h => gateBefore_link C K indArm front hC hK hI hp hx h
  · intro σ x hI hx h hs
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    simp only [theViews, hd, hB.dec, Option.getD_some] at hs ⊢
    exact hK.strGateAfterH (hC.wf hB.kok) (hC.view hB.kok) hd h hs
  · intro σ x hI hx b' hb
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    show b' = basisNamesOk (((C.store σ.core).decD x).getD dummyDecl)
    rw [hd, Option.getD_some]
    exact hK.basisNamesOkH (hC.wf hB.kok) hd hb
  · intro σ σ' x hI hp hx hk hb hf y hy
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    have hbd : basisNamesOk d = true := (hK.basisNamesOkH (hC.wf hB.kok) hd hb).symm
    have hxt : (C.store σ.core).Ext (C.store σ'.core) := by
      have hk' : (kindPartsH C K indArm).kind x σ = .ok ((), σ') := hk
      unfold KindParts.kind at hk'
      cases x with
      | defnDecl cv v hint => exact (defnM_link C K hC hK hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | thmDecl cv v => exact (thmM_link C K hC hK hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | opaqueDecl cv v => exact (opaqueM_link C K hC hK hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | axiomDecl cv => exact (axiomM_link C K hC hK hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | quotDecl k cv => exact (quotM_link C K hC hK hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | indDecl b nP => exact (hInd b nP hB hp hd hk' hbd hf).choose_spec.2.2.2.1
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hy
    have he' := Kept.decD_ext hxt he
    refine ⟨by simp only [theViews, he', Option.isSome_some], ?_⟩
    simp only [theViews, he, he']

end ConLecheX86.Link
