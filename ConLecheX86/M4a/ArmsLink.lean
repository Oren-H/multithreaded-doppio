module

public import ConLecheX86.M4a.Arms
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M6.PinsLink
public import ConLeche.Kernel.CheckDecl
public import ConLecheX86.M4a.NoStr

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

structure ColdSpec (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (K : ColdI C) : Prop where
  closedH : ∀ {st : Store} {h : Handle} {e : Expr} {b : Bool}, st.WF → st.decodeE h = some e →
    K.closedH st h = some b → b = e.looseBVarsBounded 0
  hasFvarH : ∀ {st : Store} {h : Handle} {e : Expr}, st.WF → st.decodeE h = some e →
    K.hasFvarH st h = e.hasFvar
  allLPDefinedH : ∀ {st : Store} {ps : List Handle} {h : Handle} {e : Expr} {Ps : List Name} {b : Bool},
    st.WF → st.decodeE h = some e → st.decNs ps = some Ps → K.allLPDefinedH st ps h = some b →
    b = e.allLevelParamsDefined Ps
  nodupH : ∀ {st : Store} {ps : List Handle} {Ps : List Name}, st.WF → st.decNs ps = some Ps →
    K.nodupH ps = Name.nodup Ps
  constsResolveH : ∀ {st : Store} {V : EnvV} {env : Env} {h : Handle} {e : Expr} {b : Bool},
    st.WF → EnvOKV st V env → (V.ovl = [] → st.ResOK env) → st.decodeE h = some e →
    K.constsResolveH st V (natLitStored env) (strLitKept env, byteLitStored env) h = some b →
    b = resolves env e
  litShapeOkH : ∀ {st : Store} {wk : Wk} {cv : CValH} {v : ConstantVal} {b : Bool},
    st.WF → WkOK st wk → st.decCV cv = some v → K.litShapeOkH st wk cv = some b →
    b = litShapeOk (.axiomInfo v)
  stdAxiomOkH : ∀ {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal} {b : Bool},
    st.WF → EnvOKV st V env → st.decCV cv = some v → K.stdAxiomOkH st V.wk V cv = some b →
    b = stdAxiomOk env v
  trustCompilerOkH : ∀ {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal} {b : Bool},
    st.WF → EnvOKV st V env → st.decCV cv = some v → K.trustCompilerOkH st V.wk V cv = some b →
    b = trustCompilerOk env v
  ofReduceAxOkH : ∀ {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal} {b : Bool},
    st.WF → EnvOKV st V env → st.decCV cv = some v → K.ofReduceAxOkH st V.wk V cv = some b →
    b = ofReduceAxOk env v
  quotPinHitH : ∀ {st : Store} {k : QuotKind} {cv : CValH} {v : ConstantVal} {b : Bool},
    st.WF → st.decCV cv = some v → K.quotPinHitH st k cv = some b → b = quotPinHit k v
  quotPredsOkH : ∀ {st : Store} {V : EnvV} {env : Env} {k : QuotKind} {b : Bool},
    st.WF → EnvOKV st V env → K.quotPredsOkH st V.wk V k = some b → b = quotPredsOk env.find? k
  quotFormOkH : ∀ {st : Store} {V : EnvV} {env : Env} {k : QuotKind} {cv : CValH} {v : ConstantVal}
      {b : Bool},
    st.WF → EnvOKV st V env → st.decCV cv = some v → K.quotFormOkH st V.wk V k cv = some b →
    b = quotFormOk env.find? k v
  quotAtH : ∀ {st st' : Store} {k : QuotKind} {cv : CValH} {v : ConstantVal} {c : CInfoH},
    st.WF → st.decCV cv = some v → K.quotAtH st k cv = some (c, st') →
    Kept.Grows st st' ∧ st'.WF ∧ st'.decCI c = some (quotAt k v)
  /-- the structural Nat operation's pin, at the boundary view: the guards and the
  certified equations, in the pre-insertion environment `P` (the core) and `env2 = ci :: P` (the reads) -/
  natOpArmH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {e : Expr}
      {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → (C.store s).decCI c = some (.defnInfo v e hint) →
    natOpNames.contains v.name = true → e.hasFvar = false →
    K.natOpArmH V.wk V c s = .ok ((), s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      natOpGuard ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
      natOpStoredOk ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
      certifyEqs ((pureOps .verified).isDefEq P) 2
        ((natOpEquations 0 v.name).map fun eq =>
          (Expr.substConst0 v.name e eq.1, Expr.substConst0 v.name e eq.2)) = .ok true
  /-- a certified byte array operation -/
  byteOpArmH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {e : Expr}
      {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → (C.store s).decCI c = some (.defnInfo v e hint) →
    byteOpNames.contains v.name = true → e.hasFvar = false →
    K.byteOpArmH V.wk V c s = .ok ((), s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkByteOp (pureOps .verified) P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok ()
  /-- the Nat.div/mod pin -/
  divModPinH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
      {inl : Handle × Handle} {c : CInfoH} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → InlineOK (C.store s) inl.1 inl.2 → (C.store s).decCI c = some (.defnInfo v e hint) →
    natDivModNames.contains v.name = true → e.hasFvar = false → resolves P e = true → PinsNoStr pins →
    K.divModPinH pins pst inl V.wk V c s = .ok (pst', s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkDivModPin (pureOps .verified) pins P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok ()
  /-- the certificates of the old string-literal rule at `String.ofList`, `Char.ofNat` (`checkOfListGate`) -/
  ofListGateH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
      {inl : Handle × Handle} {c : CInfoH} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → InlineOK (C.store s) inl.1 inl.2 → (C.store s).decCI c = some (.defnInfo v e hint) →
    ofListGateNames.contains v.name = true → e.hasFvar = false → resolves P e = true → PinsNoStr pins →
    K.ofListGateH pins pst inl V.wk V c s = .ok (pst', s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkOfListGate (pureOps .verified) pins P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok ()
  /-- the compiler-trust opaque's pin -/
  reducePinH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {x : Handle}
      {e : Expr},
    EnvWF P → KOK P P V s → (C.store s).decCI c = some (.axiomInfo v) → (C.store s).decodeE x = some e →
    reduceOpNames.contains v.name = true → e.hasFvar = false →
    K.reducePinH V.wk V c x s = .ok ((), s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkReducePin (pureOps .verified) P ⟨.axiomInfo v :: P.consts, P.tables⟩ v.name e = .ok ()
  basisNamesOkH : ∀ {st : Store} {x : DeclH} {d : Declaration} {b : Bool},
    st.WF → st.decD x = some d → K.basisNamesOkH st x = some b → b = basisNamesOk d
  strGateBeforeH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
      {inl : Handle × Handle} {x : DeclH} {d : Declaration},
    EnvWF P → KOK P P V s → InlineOK (C.store s) inl.1 inl.2 → (C.store s).decD x = some d →
    PinsNoStr pins →
    K.strGateBeforeH pins pst inl V.wk V x s = .ok (pst', s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      (declStoresString d = true → checkStrCertPin (pureOps .verified) pins P = .ok ())
  strGateAfterH : ∀ {st : Store} {V : EnvV} {env : Env} {x : DeclH} {d : Declaration},
    st.WF → EnvOKV st V env → st.decD x = some d → K.strGateAfterH st V x = none →
    declStoresString d = true → strGateOk env = true

theorem decCV_parts {st : Store} {cv : CValH} {v : ConstantVal} (h : st.decCV cv = some v) :
    st.decodeN cv.name = some v.name ∧ st.decNs cv.lps = some v.levelParams ∧
      st.decodeE cv.type = some v.type := by
  unfold Store.decCV at h
  cases h1 : st.decodeN cv.name <;> cases h2 : st.decNs cv.lps <;> cases h3 : st.decodeE cv.type <;>
    simp_all [bind, Option.bind, pure]
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- The lookup at a view is `none` exactly where the denoted environment has no constant. -/
theorem findV_none_iff {st : Store} {V : EnvV} {env : Env} {n : Handle} {N : Name}
    (hV : EnvOKV st V env) (hn : st.decodeN n = some N) (h : (V.findV st n).isSome = false) :
    (env.find? N).isSome = false := by
  have := hV.find n N hn
  cases hf : V.findV st n with
  | none => rw [hf] at this; simp at this; rw [← this]; rfl
  | some c => rw [hf] at h; cases h

/-- The pure `checkConstantVal` at the verified operations, in the pure monad. -/
abbrev pureCCV (env : Env) (v : ConstantVal) (aO aR aS : Bool) : CheckM Unit :=
  checkConstantVal (pureOps .verified) env v aO aR aS

/-- **An accepted constant check at a view is the pure check's accept** at the environment the view
denotes; the core's invariant is kept and the store only grows. -/
theorem checkConstantValAt_link (hC : CoreSpec C KOK) {K : ColdI C} (hK : ColdSpec C KOK K)
    {P env : Env} {V : EnvV} {c c' : C.CS} {cv : CValH} {v : ConstantVal} {aO aR aS : Bool}
    (henv : EnvWF env) (hk : KOK P env V c) (hres : V.ovl = [] → (C.store c).ResOK env)
    (hd : (C.store c).decCV cv = some v)
    (h : checkConstantValAt C K V cv aO aR aS c = .ok ((), c')) :
    KOK P env V c' ∧ (C.store c).Ext (C.store c') ∧ pureCCV env v aO aR aS = .ok () ∧
      resolves env v.type = true := by
  have hwf := hC.wf hk
  have hV := hC.view hk
  have hwk := hV.wk
  obtain ⟨hN, hPs, hT⟩ := decCV_parts hd
  unfold checkConstantValAt at h
  simp only at h
  split at h
  · exact nomatch h
  next hfind =>
  split at h
  · exact nomatch h
  next hop =>
  split at h
  · exact nomatch h
  next hred =>
  split at h
  · exact nomatch h
  next hsorry =>
  split at h
  · exact nomatch h
  · exact nomatch h
  next hlit =>
  split at h
  · exact nomatch h
  next hnd =>
  split at h
  · exact nomatch h
  · exact nomatch h
  next hcl =>
  split at h
  · exact nomatch h
  next hfv =>
  split at h
  · exact nomatch h
  · exact nomatch h
  next hlp =>
  split at h
  · exact nomatch h
  next c1 hr =>
  have hc1 : c1 = c ∧ K.constsResolveH (C.store c) V (natLitStored env) (strLitKept env, byteLitStored env) cv.type
      = some true := by
    unfold resolveAt at hr
    simp only [natLitH_eq hwf hwk hV, litFlagsH_eq hwf hwk hV] at hr
    split at hr
    · next hh => exact ⟨((Prod.mk.inj (Except.ok.inj hr)).2).symm, hh⟩
    · exact nomatch hr
    · exact nomatch hr
  obtain ⟨rfl, hcr⟩ := hc1
  split at h
  · exact nomatch h
  next ty c2 hinf =>
  split at h
  · exact nomatch h
  next u c3 hens =>
  obtain rfl : c3 = c' := (Prod.mk.inj (Except.ok.inj h)).2
  have fFind := findV_none_iff hV hN (by simpa using hfind)
  have fOp : (natOpName v.name && !aO) = false := by
    rw [← natOpNameH_iff hwf hwk hN]; simpa using hop
  have fRed : (reduceOpNames.contains v.name && !aR) = false := by
    rw [← reduceOpNamesH_iff hwf hwk hN]; simpa using hred
  have fSorry : (sorryAxNameAt v.name && !aS) = false := by
    rw [← sorryAxNameAtH_iff hwf hwk hN]; simpa using hsorry
  have fLit : litShapeOk (.axiomInfo v) = true := (hK.litShapeOkH hwf hwk hd hlit).symm
  have fNd : Name.nodup v.levelParams = true := by
    rw [← hK.nodupH hwf hPs]; simpa using hnd
  have fCl : v.type.looseBVarsBounded 0 = true := (hK.closedH hwf hT hcl).symm
  have fFv : v.type.hasFvar = false := by
    rw [← hK.hasFvarH hwf hT]; simpa using hfv
  have fLp : v.type.allLevelParamsDefined v.levelParams = true :=
    (hK.allLPDefinedH hwf hT hPs hlp).symm
  have fResT : resolves env v.type = true := (hK.constsResolveH hwf hV hres hT hcr).symm
  have fRes : v.type.constsResolve env = true := constsResolve_of_resolves fResT
  have hsc : Expr.WScoped 0 v.type := Expr.WScoped.of_not_hasFvar fFv
  obtain ⟨hk2, hx2, tyE, htyE, htysc, hinfP⟩ := hC.infer henv hk hT hsc hinf
  obtain ⟨hk3, hx3, uL, _, hensP⟩ := hC.ensureSort henv hk2 htyE htysc hens
  refine ⟨hk3, hx2.trans hx3, ?_, fResT⟩
  simp only [pureCCV, checkConstantVal, fFind, fOp, fRed, fSorry, fLit, fNd, fCl, fFv, fLp, fRes,
    hinfP, hensP]
  simp [hensP, bind, Except.bind, pure, Except.pure]

end ConLecheX86.Link
