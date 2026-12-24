module

public import ConLecheX86.M4a.ArmsParts
public import ConLecheX86.M4a.PinnedLink
public import ConLecheX86.M3k.Install
public import ConLecheX86.M4a.ConstRes
public import ConLecheX86.M2.KindRun
public import ConLecheX86.M2.KindHead
import ConLecheX86.M2.FactsH

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

variable (C) (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit)
  (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH))

/-! ## The boundary after an install, and after a record that installs nothing -/

/-- The pure environment after one install. -/
abbrev push1 (P : Env) (ci : ConstantInfo) : Env := ⟨ci :: P.consts, P.tables⟩

theorem push1_find {P : Env} {ci : ConstantInfo} (hfresh : P.find? ci.name = none) {n : Name}
    {x : ConstantInfo} (h : P.find? n = some x) : (push1 P ci).find? n = some x := by
  have hne : (ci.name == n) = false := by
    cases hb : (ci.name == n)
    · rfl
    · have := beq_iff_eq.mp hb; subst this; rw [hfresh] at h; cases h
  simp only [Env.find?, List.find?_cons, hne]
  exact h

/-- What `P` stores is stored after a fresh push. -/
theorem push1_mono {P : Env} {ci : ConstantInfo} (hfresh : P.find? ci.name = none) (n : Name)
    (h : (P.find? n).isSome = true) : ((push1 P ci).find? n).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  rw [push1_find hfresh hx]; rfl

/-- **The install at the end of an arm**: from the boundary invariant at `P`, the core's invariant at
the boundary view on the core state `c4` the parts left, a record decoding to `ci` whose name `P` does
not store and whose terms resolve once it is stored, and con-leche's pure accept with result `push1 P ci`, the
install gives the boundary invariant at `push1 P ci` (`CoreSpec.install`, D2's link for the facts). -/
theorem installH_finish (hC : CoreSpec C KOK) {σ σ' : DS C} {c4 : C.CS} {P : Env} {d : Declaration}
    {c : CInfoH} {ci : ConstantInfo}
    (hB : BInv C KOK σ P) (hk4 : KOK P P (view σ) c4) (hx4 : (C.store σ.core).Ext (C.store c4))
    (hci : (C.store c4).decCI c = some ci) (hfresh : P.find? ci.name = none)
    (hpure : checkDeclKind (pureOps .verified) σ.pins P d = .ok (push1 P ci))
    (hrt : EnvWF (push1 P ci) → Kept.ConstResT (push1 P ci) ci)
    (h : installH C c { σ with core := c4 } = .ok ((), σ'))
    (hf : Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true) (hbn : basisNamesOk d = true) :
    ∃ P', BInv C KOK σ' P' ∧ σ'.pins = σ.pins ∧ σ'.wk = σ.wk ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ checkDeclKind (pureOps .verified) σ.pins P d = .ok P' := by
  rw [installH_eq] at h
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
  simp only at hf
  have hwf4 := hC.wf hk4
  have hbase4 : EnvOK (C.store c4) σ.env P := hC.base hk4
  have hV4 := hC.view hk4
  have hwk4 : WkOK (C.store c4) σ.wk := hV4.wk
  have hres4 := hC.res hk4
  obtain ⟨hm, hR, hok', hv', hL, hQ⟩ :=
    installH_store_spec' hwf4 hbase4 hwk4 hres4 hci hfresh
  rw [hC.store_with] at hf ⊢
  have hH : HeadEnv (push1 P ci) := Kept.kind_headEnv hB.facts.tables hB.envWF (Kept.natTrioB_of hB.facts.stored.natTrio) hpure
    (Kept.factsOkH_sound hok' hv'.wk hL hQ hf).1 hbn
  have hwfP' : EnvWF (push1 P ci) := Kept.kind_envWF hB.envWF hpure
  have hpush : push1 P ci = P.pushDelta [ci] [] := by simp [push1, Env.pushDelta]
  have hfacts : Kept.Facts (push1 P ci) :=
    Kept.Facts.of_factsOkH hB.facts hwfP' hpush (fun _ _ hx => push1_find hfresh hx) hok' hv'.wk
      hL hQ hf (fun c hc => by rw [List.mem_singleton.mp hc]; exact hrt hwfP') (fun _ ht => nomatch ht) hH
  have hkok := hC.install (V' := EnvV.ofT (σ.env.pushConst (C.store c4) c).2 σ.wk) hk4 rfl
    (Kept.envExt_of_kind hB.facts.storedT hpure) hm hR hok' hv' hH hfacts.storedT
  refine ⟨push1 P ci, ⟨hkok, ?_, hfacts, hwfP', ?_⟩, rfl, rfl, hx4.trans (Kept.meta_ext hm).1, hpure⟩
  · rw [hC.store_with]
    exact hok'.decode
  · simp only [hC.store_with]
    exact hB.inl.ext (hx4.trans (Kept.meta_ext hm).1)

/-- **A record that installs nothing** (`sorryAx`): the boundary invariant at `P` again. -/
theorem skip_finish {σ : DS C} {c1 : C.CS} {P : Env} {d : Declaration}
    (hB : BInv C KOK σ P) (hk1 : KOK P P (view σ) c1) (hx1 : (C.store σ.core).Ext (C.store c1))
    (hpure : checkDeclKind (pureOps .verified) σ.pins P d = .ok P) :
    ∃ P', BInv C KOK { σ with core := c1 } P' ∧ σ.pins = σ.pins ∧ σ.wk = σ.wk ∧
      (C.store σ.core).Ext (C.store c1) ∧ checkDeclKind (pureOps .verified) σ.pins P d = .ok P' :=
  ⟨P, ⟨hk1, EnvT.decode_ext hx1 hB.dec, hB.facts, hB.envWF, hB.inl.ext hx1⟩, rfl, rfl, hx1, hpure⟩

/-- The structural Nat operation's pure facts at `env2 = ci :: P`. -/
def NatOpFacts (P : Env) (v : ConstantVal) (e : Expr) (hint : ReducibilityHint) : Prop :=
  natOpGuard ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
  natOpStoredOk ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
  certifyEqs ((pureOps .verified).isDefEq P) 2
    ((natOpEquations 0 v.name).map fun eq =>
      (Expr.substConst0 v.name e eq.1, Expr.substConst0 v.name e eq.2)) = .ok true

theorem find_cons_defn (vv : ConstantVal) (e : Expr) (hint : ReducibilityHint) (l : List ConstantInfo) :
    List.find? (fun x => x.name == vv.name) (.defnInfo vv e hint :: l) = some (.defnInfo vv e hint) := by
  simp [ConstantInfo.name, ConstantInfo.toConstantVal]

/-- **The definition arm after the constant's and the value's checks**: the four pinned operations, one after the
other, then the install. From the core state `c2` those checks left and their pure facts. -/
theorem defnTail_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {cv : CValH} {v : Handle}
    {hint : ReducibilityHint} {σ σ' : DS C} {P : Env} {vv : ConstantVal} {e : Expr} {c2 : C.CS}
    (hB : BInv C KOK σ P) (hpn : PinsNoStr σ.pins) (hcv : (C.store σ.core).decCV cv = some vv) (he : (C.store σ.core).decodeE v = some e)
    (hk2 : KOK P P (view σ) c2) (hx12 : (C.store σ.core).Ext (C.store c2))
    (hccv : pureCCV P vv true false false = .ok ()) (hrty : resolves P vv.type = true) (hval : ValueFacts P vv e)
    (h : (match (if natOpNamesH σ.wk cv.name then
              liftC C (K.natOpArmH σ.wk (EnvV.ofT σ.env σ.wk) (.defnInfo cv v hint)) { σ with core := c2 }
            else .ok ((), { σ with core := c2 })) with
        | .error e => .error e
        | .ok ((), σ3) =>
        match (if byteOpNamesH σ3.wk cv.name then
              liftC C (K.byteOpArmH σ3.wk (EnvV.ofT σ.env σ.wk) (.defnInfo cv v hint)) σ3
            else .ok ((), σ3)) with
        | .error e => .error e
        | .ok ((), σ4) =>
        match (if natDivModNamesH σ4.wk cv.name then
              pinC C (K.divModPinH σ4.pins σ4.pst σ4.inl σ4.wk (EnvV.ofT σ.env σ.wk) (.defnInfo cv v hint)) σ4
            else .ok ((), σ4)) with
        | .error e => .error e
        | .ok ((), σ5) =>
        match (if ofListGateNamesH σ5.wk cv.name then
              pinC C (K.ofListGateH σ5.pins σ5.pst σ5.inl σ5.wk (EnvV.ofT σ.env σ.wk) (.defnInfo cv v hint)) σ5
            else .ok ((), σ5)) with
        | .error e => .error e
        | .ok ((), σ6) => installH C (.defnInfo cv v hint) σ6 : Except Exit (Unit × DS C)) = .ok ((), σ'))
    (hf : Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true) (hbn : basisNamesOk (.defnDecl vv e hint) = true) :
    ∃ P', BInv C KOK σ' P' ∧ σ'.pins = σ.pins ∧ σ'.wk = σ.wk ∧ (C.store σ.core).Ext (C.store σ'.core) ∧
      checkDeclKind (pureOps .verified) σ.pins P (.defnDecl vv e hint) = .ok P' := by
  have hci2 : (C.store c2).decCI (.defnInfo cv v hint) = some (.defnInfo vv e hint) := by
    simp [Store.decCI, decCV_ext hx12 hcv, decodeE_ext hx12 he]
  have hN2 := (decCV_parts (decCV_ext hx12 hcv)).1
  have hwf2 := hC.wf hk2
  have hwk2 : WkOK (C.store c2) σ.wk := (hC.view hk2).wk
  have hfresh := pureCCV_fresh hccv
  have hpure : (natOpNames.contains vv.name = true → NatOpFacts P vv e hint) →
      (byteOpNames.contains vv.name = true → checkByteOp (pureOps .verified) P
        ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok ()) →
      (natDivModNames.contains vv.name = true →
        checkDivModPin (pureOps .verified) σ.pins P ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok ()) →
      (ofListGateNames.contains vv.name = true →
        checkOfListGate (pureOps .verified) σ.pins P ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok ()) →
      checkDeclKind (pureOps .verified) σ.pins P (.defnDecl vv e hint) =
        .ok (push1 P (.defnInfo vv e hint)) := by
    intro hn hb hdm hl
    simp only [pureCCV] at hccv
    have hl' : checkOfListGate (pureOps .verified) σ.pins P
        ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok () := by
      by_cases hc : ofListGateNames.contains vv.name = true
      · exact hl hc
      · simp only [checkOfListGate, hc]; rfl
    simp only [checkDeclKind, hccv, checkDefnVal_ok hval]
    cases hc1 : natOpNames.contains vv.name <;> cases hc2 : byteOpNames.contains vv.name <;>
      cases hc3 : natDivModNames.contains vv.name
    · simp [hl', Bind.bind, Except.bind, Pure.pure, Except.pure]
    · simp [hdm hc3, hl', Bind.bind, Except.bind, Pure.pure, Except.pure]
    · simp [hb hc2, hl', Bind.bind, Except.bind, Pure.pure, Except.pure]
    · simp [hb hc2, hdm hc3, hl', Bind.bind, Except.bind, Pure.pure, Except.pure]
    · obtain ⟨f1, f2, f3⟩ := hn hc1
      simp [f1, f2, f3, hl', Env.find?, find_cons_defn, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · obtain ⟨f1, f2, f3⟩ := hn hc1
      simp [f1, f2, f3, hdm hc3, hl', Env.find?, find_cons_defn, Bind.bind, Except.bind, Pure.pure,
        Except.pure]
    · obtain ⟨f1, f2, f3⟩ := hn hc1
      simp [f1, f2, f3, hb hc2, hl', Env.find?, find_cons_defn, Bind.bind, Except.bind, Pure.pure,
        Except.pure]
    · obtain ⟨f1, f2, f3⟩ := hn hc1
      simp [f1, f2, f3, hb hc2, hdm hc3, hl', Env.find?, find_cons_defn, Bind.bind, Except.bind, Pure.pure,
        Except.pure]
  split at h
  · exact nomatch h
  next σ3 h3 =>
  obtain ⟨c3, rfl, hk3, hx3, hn⟩ : ∃ c3, σ3 = { σ with core := c3 } ∧ KOK P P (view σ) c3 ∧
      (C.store c2).Ext (C.store c3) ∧ (natOpNames.contains vv.name = true → NatOpFacts P vv e hint) := by
    split at h3
    next hr =>
      obtain ⟨c3, hrun, rfl⟩ := liftC_ok h3
      obtain ⟨hk3, hx3, f1, f2, f3⟩ := hK.natOpArmH hB.envWF hk2 hci2
        (by rw [← natOpNamesH_iff hwf2 hwk2 hN2]; exact hr) hval.noFvar hrun
      exact ⟨c3, rfl, hk3, hx3, fun _ => ⟨f1, f2, f3⟩⟩
    next hr =>
      obtain rfl := (Prod.mk.inj (Except.ok.inj h3)).2
      exact ⟨c2, rfl, hk2, Store.Ext.refl _, fun hc => absurd hc (by
        rw [← natOpNamesH_iff hwf2 hwk2 hN2]; exact hr)⟩
  have hwf3 := hC.wf hk3
  have hwk3 : WkOK (C.store c3) σ.wk := (hC.view hk3).wk
  have hci3 := decCI_ext hx3 hci2
  have hN3 := (decCV_parts (decCV_ext (hx12.trans hx3) hcv)).1
  split at h
  · exact nomatch h
  next σ4 h4 =>
  obtain ⟨c4, rfl, hk4, hx4, hb⟩ : ∃ c4, σ4 = { σ with core := c4 } ∧ KOK P P (view σ) c4 ∧
      (C.store c3).Ext (C.store c4) ∧ (byteOpNames.contains vv.name = true →
        checkByteOp (pureOps .verified) P ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok ()) := by
    split at h4
    next hr =>
      obtain ⟨c4, hrun, rfl⟩ := liftC_ok h4
      obtain ⟨hk4, hx4, hp⟩ := hK.byteOpArmH hB.envWF hk3 hci3
        (by rw [← byteOpNamesH_iff hwf3 hwk3 hN3]; exact hr) hval.noFvar hrun
      exact ⟨c4, rfl, hk4, hx4, fun _ => hp⟩
    next hr =>
      obtain rfl := (Prod.mk.inj (Except.ok.inj h4)).2
      exact ⟨c3, rfl, hk3, Store.Ext.refl _, fun hc => absurd hc (by
        rw [← byteOpNamesH_iff hwf3 hwk3 hN3]; exact hr)⟩
  have hwf4 := hC.wf hk4
  have hwk4 : WkOK (C.store c4) σ.wk := (hC.view hk4).wk
  have hci4 := decCI_ext hx4 hci3
  have hN4 := (decCV_parts (decCV_ext ((hx12.trans hx3).trans hx4) hcv)).1
  split at h
  · exact nomatch h
  next σ5 h5 =>
  obtain ⟨c5, p5, rfl, hk5, hx5, hdm⟩ : ∃ c5 p5, σ5 = { σ with core := c5, pst := p5 } ∧ KOK P P (view σ) c5 ∧
      (C.store c4).Ext (C.store c5) ∧ (natDivModNames.contains vv.name = true →
        checkDivModPin (pureOps .verified) σ.pins P ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok ()) := by
    split at h5
    next hr =>
      obtain ⟨p, c5, hrun, rfl⟩ := pinC_ok h5
      obtain ⟨hk5, hx5, hp⟩ := hK.divModPinH hB.envWF hk4 (hB.inl.ext ((hx12.trans hx3).trans hx4)) hci4
        (by rw [← natDivModNamesH_iff hwf4 hwk4 hN4]; exact hr) hval.noFvar hval.res hpn hrun
      exact ⟨c5, p, rfl, hk5, hx5, fun _ => hp⟩
    next hr =>
      obtain rfl := (Prod.mk.inj (Except.ok.inj h5)).2
      exact ⟨c4, σ.pst, rfl, hk4, Store.Ext.refl _, fun hc => absurd hc (by
        rw [← natDivModNamesH_iff hwf4 hwk4 hN4]; exact hr)⟩
  have hwf5 := hC.wf hk5
  have hwk5 : WkOK (C.store c5) σ.wk := (hC.view hk5).wk
  have hci5 := decCI_ext hx5 hci4
  have hx15 := ((hx12.trans hx3).trans hx4).trans hx5
  have hN5 := (decCV_parts (decCV_ext hx15 hcv)).1
  split at h
  · exact nomatch h
  next σ6 h6 =>
  obtain ⟨c6, p6, rfl, hk6, hx6, hl⟩ : ∃ c6 p6, σ6 = { σ with core := c6, pst := p6 } ∧ KOK P P (view σ) c6 ∧
      (C.store c5).Ext (C.store c6) ∧ (ofListGateNames.contains vv.name = true →
        checkOfListGate (pureOps .verified) σ.pins P ⟨.defnInfo vv e hint :: P.consts, P.tables⟩ vv.name = .ok ()) := by
    split at h6
    next hr =>
      obtain ⟨p, c6, hrun, rfl⟩ := pinC_ok h6
      obtain ⟨hk6, hx6, hp⟩ := hK.ofListGateH hB.envWF hk5 (hB.inl.ext hx15) hci5
        (by rw [← ofListGateNamesH_iff hwf5 hwk5 hN5]; exact hr) hval.noFvar hval.res hpn hrun
      exact ⟨c6, p, rfl, hk6, hx6, fun _ => hp⟩
    next hr =>
      obtain rfl := (Prod.mk.inj (Except.ok.inj h6)).2
      exact ⟨c5, p5, rfl, hk5, Store.Ext.refl _, fun hc => absurd hc (by
        rw [← ofListGateNamesH_iff hwf5 hwk5 hN5]; exact hr)⟩
  exact installH_finish (σ := { σ with pst := p6 }) C hC hB.withPst hk6 (hx15.trans hx6)
    (decCI_ext hx6 hci5) hfresh (hpure hn hb hdm hl)
    (fun _ => constResT_plain (push1_mono hfresh) hrty (fun _ _ _ he => by cases he; exact hval.res)
      (fun _ _ _ _ _ he => nomatch he)) h hf hbn

theorem defnM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {cv : CValH} {v : Handle}
    {hint : ReducibilityHint} : ArmOK C KOK (defnM C K cv v hint) (.defnDecl cv v hint) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, e, hcv, he, rfl⟩ := decD_defn hd
  unfold defnM at h
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_link hC hK hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  have hT := pureCCV_noFvar hccv
  split at h
  · exact nomatch h
  next σ2 h2 =>
  obtain ⟨hσ2, hk2, hx2, hval⟩ :=
    valueM_link (σ := { σ with core := c1 }) hC hK hB.envWF hk1 (decCV_ext hx1 hcv)
      (decodeE_ext hx1 he) hT h2
  obtain ⟨c2, rfl⟩ : ∃ c2, σ2 = { σ with core := c2 } := ⟨_, hσ2⟩
  have hx12 := hx1.trans hx2
  exact defnTail_link C K hC hK hB hpn hcv he hk2 hx12 hccv hrty hval h hf hbd

theorem thmM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {cv : CValH} {v : Handle} :
    ArmOK C KOK (thmM C K cv v) (.thmDecl cv v) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, e, hcv, he, rfl⟩ := decD_thm hd
  unfold thmM at h
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_link hC hK hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  have hT := pureCCV_noFvar hccv
  split at h
  · exact nomatch h
  next σ2 h2 =>
  obtain ⟨hσ2, hk2, hx2, hprop⟩ :=
    propM_link (σ := { σ with core := c1 }) hC hB.envWF hk1 (decCV_ext hx1 hcv) hT h2
  obtain ⟨c2, rfl⟩ : ∃ c2, σ2 = { σ with core := c2 } := ⟨_, hσ2⟩
  split at h
  · exact nomatch h
  next σ3 h3 =>
  obtain ⟨hσ3, hk3, hx3, hval⟩ :=
    valueM_link (σ := { σ with core := c2 }) hC hK hB.envWF hk2 (decCV_ext (hx1.trans hx2) hcv)
      (decodeE_ext (hx1.trans hx2) he) hT h3
  obtain ⟨c3, rfl⟩ : ∃ c3, σ3 = { σ with core := c3 } := ⟨_, hσ3⟩
  have hx13 := hx1.trans (hx2.trans hx3)
  have hci : (C.store c3).decCI (.thmInfo cv) = some (.thmInfo vv) := by
    simp [Store.decCI, decCV_ext hx13 hcv]
  have hpure : checkDeclKind (pureOps .verified) σ.pins P (.thmDecl vv e) =
      .ok (push1 P (.thmInfo vv)) := by
    simp only [pureCCV] at hccv
    simp only [checkDeclKind, hccv, checkThmVal_ok hprop hval]
    rfl
  exact installH_finish C hC hB hk3 hx13 hci (pureCCV_fresh hccv) hpure
    (fun _ => constResT_plain (push1_mono (pureCCV_fresh hccv)) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf hbd

theorem opaqueM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {cv : CValH} {v : Handle} :
    ArmOK C KOK (opaqueM C K cv v) (.opaqueDecl cv v) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, e, hcv, he, rfl⟩ := decD_opaque hd
  unfold opaqueM at h
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_link hC hK hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  have hT := pureCCV_noFvar hccv
  split at h
  · exact nomatch h
  next σ2 h2 =>
  obtain ⟨hσ2, hk2, hx2, hval⟩ :=
    valueM_link (σ := { σ with core := c1 }) hC hK hB.envWF hk1 (decCV_ext hx1 hcv)
      (decodeE_ext hx1 he) hT h2
  obtain ⟨c2, rfl⟩ : ∃ c2, σ2 = { σ with core := c2 } := ⟨_, hσ2⟩
  have hx12 := hx1.trans hx2
  have hci2 : (C.store c2).decCI (.axiomInfo cv) = some (.axiomInfo vv) := by
    simp [Store.decCI, decCV_ext hx12 hcv]
  have hN2 := (decCV_parts (decCV_ext hx12 hcv)).1
  have hwf2 := hC.wf hk2
  have hwk2 : WkOK (C.store c2) σ.wk := (hC.view hk2).wk
  have hpureOf : (reduceOpNames.contains vv.name = true →
      checkReducePin (pureOps .verified) P ⟨.axiomInfo vv :: P.consts, P.tables⟩ vv.name e = .ok ()) →
      checkDeclKind (pureOps .verified) σ.pins P (.opaqueDecl vv e) = .ok (push1 P (.axiomInfo vv)) := by
    intro hred
    simp only [pureCCV] at hccv
    simp only [checkDeclKind, hccv, checkOpaqueVal_ok hval]
    cases hc : reduceOpNames.contains vv.name
    · rfl
    · simp [hred hc, Bind.bind, Except.bind, Pure.pure, Except.pure]
  dsimp only at h
  cases hrr : reduceOpNamesH σ.wk cv.name
  · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at h
    refine installH_finish C hC hB hk2 hx12 hci2 (pureCCV_fresh hccv) (hpureOf fun hc => ?_)
      (fun _ => constResT_plain (push1_mono (pureCCV_fresh hccv)) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf hbd
    rw [reduceOpNamesH_iff hwf2 hwk2 hN2] at hrr
    rw [hrr] at hc; cases hc
  · simp only [hrr, ↓reduceIte] at h
    split at h
    · exact nomatch h
    next σ3 h3 =>
    obtain ⟨c3, hrun, rfl⟩ := liftC_ok h3
    obtain ⟨hk3, hx3, hpin⟩ := hK.reducePinH hB.envWF hk2 hci2 (decodeE_ext hx12 he)
      (by rw [← reduceOpNamesH_iff hwf2 hwk2 hN2]; exact hrr) hval.noFvar hrun
    exact installH_finish C hC hB hk3 (hx12.trans hx3) (decCI_ext hx3 hci2) (pureCCV_fresh hccv)
      (hpureOf fun _ => hpin)
      (fun _ => constResT_plain (push1_mono (pureCCV_fresh hccv)) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf hbd

/-- A name test on handles as an equation on the decoded name. -/
theorem nameIs_eq {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF) (hwk : WkOK st wk)
    (hd : st.decodeN h = some N) (k : WkN) : nameIs wk h k = true ↔ N = k.name := by
  rw [nameIs_iff hwf hwk hd k]; exact beq_iff_eq

theorem quotM_gen (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {k : QuotKind} {cv : CValH}
    {σ σ' : DS C} {P : Env} {d : Declaration} {vv : ConstantVal}
    (hB : BInv C KOK σ P) (hcv : (C.store σ.core).decCV cv = some vv)
    (hdk : checkDeclKind (pureOps .verified) σ.pins P d = (checkQuotRecord P k vv : CheckM Env))
    (h : quotM C K k cv σ = .ok ((), σ'))
    (hf : Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true) (hbn : basisNamesOk d = true) :
    ∃ P', BInv C KOK σ' P' ∧ σ'.pins = σ.pins ∧ σ'.wk = σ.wk ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ checkDeclKind (pureOps .verified) σ.pins P d = .ok P' := by
  have hwf := hC.wf hB.kok
  have hV : EnvOKV (C.store σ.core) (view σ) P := hC.view hB.kok
  unfold quotM at h
  simp only at h
  split at h
  · exact nomatch h
  · exact nomatch h
  next hp =>
  have fPin : quotPinHit k vv = true := (hK.quotPinHitH hwf hcv hp).symm
  split at h
  · exact nomatch h
  · exact nomatch h
  next hq =>
  have fPreds : quotPredsOk P.find? k = true := (hK.quotPredsOkH hwf hV hq).symm
  split at h
  · exact nomatch h
  · exact nomatch h
  next hfm =>
  have fForm : quotFormOk P.find? k vv = true := (hK.quotFormOkH hwf hV hcv hfm).symm
  split at h
  · exact nomatch h
  next c st1 hat =>
  obtain ⟨hg, hwf1, hci⟩ := hK.quotAtH hwf hcv hat
  have hk1 := hC.grow hB.kok hg hwf1
  unfold installBasisH at h
  split at h
  · exact nomatch h
  next hnd =>
  have hci' : (C.store (C.withStore σ.core st1)).decCI c = some (quotAt k vv) := by
    rw [hC.store_with]; exact hci
  have hfresh : P.find? (quotAt k vv).name = none := by
    have hok : EnvOK st1 σ.env P := by
      have := hC.base hk1; rw [hC.store_with] at this; exact this
    have hfd := hok.find c.cv.name _ (decCI_name hci)
    simp only [hC.store_with, EnvT.declared] at hnd
    cases hfh : σ.env.findH st1 c.cv.name with
    | none => rw [hfh] at hfd; exact hfd.symm
    | some _ => rw [hfh] at hnd; exact absurd rfl hnd
  have hpure : checkDeclKind (pureOps .verified) σ.pins P d = .ok (push1 P (quotAt k vv)) := by
    rw [hdk]
    simp [checkQuotRecord, fPin, fPreds, fForm, installBasisDecl, hfresh, Pure.pure, Except.pure]
  exact installH_finish C hC hB hk1 (by rw [hC.store_with]; exact hg.ext) hci' hfresh hpure
    (fun hw => constResT_quotAt hw (List.mem_cons_self ..)) h hf hbn

theorem quotM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {k : QuotKind} {cv : CValH} :
    ArmOK C KOK (quotM C K k cv) (.quotDecl k cv) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, hcv, rfl⟩ := decD_quot hd
  exact quotM_gen C K hC hK hB hcv rfl h hf hbd

theorem axiomM_link (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) {cv : CValH} :
    ArmOK C KOK (axiomM C K cv) (.axiomDecl cv) := by
  intro σ σ' P d hB hpn hd h hbd hf
  obtain ⟨vv, hcv, rfl⟩ := decD_axiom hd
  have hwf := hC.wf hB.kok
  have hwk : WkOK (C.store σ.core) σ.wk := (hC.view hB.kok).wk
  have hN := (decCV_parts hcv).1
  unfold axiomM at h
  split at h
  next hq =>
    have hname : vv.name = quotSoundName := (nameIs_eq hwf hwk hN _).mp hq
    exact quotM_gen C K hC hK hB hcv (by simp [checkDeclKind, hname]) h hf hbd
  next hq =>
  have hname : ¬ vv.name = quotSoundName := fun e => hq ((nameIs_eq hwf hwk hN _).mpr e)
  split at h
  · exact nomatch h
  next σ1 h1 =>
  obtain ⟨hσ1, hk1, hx1, hccv, hrty⟩ := checkConstantValM_link hC hK hB.envWF hB.kok hcv h1
  obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with core := c1 } := ⟨_, hσ1⟩
  dsimp only at h
  have hcv1 := decCV_ext hx1 hcv
  have hwf1 := hC.wf hk1
  have hV1 : EnvOKV (C.store c1) (view σ) P := hC.view hk1
  have hwk1 : WkOK (C.store c1) σ.wk := hV1.wk
  have hN1 := (decCV_parts hcv1).1
  have hci1 : (C.store c1).decCI (.axiomInfo cv) = some (.axiomInfo vv) := by
    simp [Store.decCI, hcv1]
  have hfresh := pureCCV_fresh hccv
  simp only [pureCCV] at hccv
  have hfin := fun (hpure : checkDeclKind (pureOps .verified) σ.pins P (.axiomDecl vv) =
      .ok (push1 P (.axiomInfo vv))) (h : installH C (.axiomInfo cv) { σ with core := c1 } = .ok ((), σ')) =>
    installH_finish C hC hB hk1 hx1 hci1 hfresh hpure
      (fun _ => constResT_plain (push1_mono hfresh) hrty (fun _ _ _ he => nomatch he)
      (fun _ _ _ _ _ he => nomatch he)) h hf hbd
  split at h
  · exact nomatch h
  next hs =>
    have fs : stdAxiomOk P vv = true := (hK.stdAxiomOkH hwf1 hV1 hcv1 hs).symm
    exact hfin (by simp [checkDeclKind, hname, hccv, fs, Bind.bind, Except.bind, Pure.pure,
      Except.pure]) h
  next hs =>
  have fs : stdAxiomOk P vv = false := (hK.stdAxiomOkH hwf1 hV1 hcv1 hs).symm
  split at h
  next htc =>
    have htn : vv.name = trustCompilerName := (nameIs_eq hwf1 hwk1 hN1 _).mp htc
    split at h
    · exact nomatch h
    next ht =>
      have ft : trustCompilerOk P vv = true := (hK.trustCompilerOkH hwf1 hV1 hcv1 ht).symm
      exact hfin (by simp [checkDeclKind, hname, hccv, fs, eq_true htn, ft, Bind.bind, Except.bind,
        Pure.pure, Except.pure]) h
    · exact nomatch h
  next htc =>
  have htn : ¬ vv.name = trustCompilerName := fun e => htc ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)
  split at h
  next hor =>
    have hon : vv.name = ofReduceNatName ∨ vv.name = ofReduceBoolName := by
      rcases Bool.or_eq_true_iff.mp hor with h' | h'
      · exact .inl ((nameIs_eq hwf1 hwk1 hN1 _).mp h')
      · exact .inr ((nameIs_eq hwf1 hwk1 hN1 _).mp h')
    split at h
    · exact nomatch h
    next ho =>
      have fo : ofReduceAxOk P vv = true := (hK.ofReduceAxOkH hwf1 hV1 hcv1 ho).symm
      exact hfin (by simp [checkDeclKind, hname, hccv, fs, htn, eq_true hon, fo, Bind.bind, Except.bind,
        Pure.pure, Except.pure]) h
    · exact nomatch h
  next hor =>
  have hon : ¬ (vv.name = ofReduceNatName ∨ vv.name = ofReduceBoolName) := by
    rintro (e | e)
    · exact hor (Bool.or_eq_true_iff.mpr (.inl ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
    · exact hor (Bool.or_eq_true_iff.mpr (.inr ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
  split at h
  · exact nomatch h
  next hpc =>
  have hpn : ¬ (vv.name = propextName ∨ vv.name = choiceName) := by
    rintro (e | e)
    · exact hpc (Bool.or_eq_true_iff.mpr (.inl ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
    · exact hpc (Bool.or_eq_true_iff.mpr (.inr ((nameIs_eq hwf1 hwk1 hN1 _).mpr e)))
  split at h
  next hsa =>
    have hsn : vv.name = sorryAxName := (nameIs_eq hwf1 hwk1 hN1 _).mp hsa
    obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
    exact skip_finish C hB hk1 hx1 (by simp [checkDeclKind, hname, hccv, fs, htn, hon, hpn, eq_true hsn,
      Bind.bind, Except.bind, Pure.pure, Except.pure])
  · exact nomatch h

end ConLecheX86.Link
