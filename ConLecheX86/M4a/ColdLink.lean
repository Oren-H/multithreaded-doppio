module

public import ConLecheX86.M4a.Cold
public import ConLecheX86.M4a.ArmsLink
public import ConLecheX86.M4a.WalksLink
public import ConLecheX86.M4a.PinnedLink
public import ConLecheX86.M4a.QuotGrows

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- The pinned arms' clauses of `ColdSpec`, for `pa`. -/
structure PinArmsSpec (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (pa : PinArms C) : Prop where
  natOpArmH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {e : Expr}
      {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → (C.store s).decCI c = some (.defnInfo v e hint) →
    natOpNames.contains v.name = true → e.hasFvar = false →
    pa.natOpArmH V.wk V c s = .ok ((), s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      natOpGuard ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
      natOpStoredOk ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
      certifyEqs ((pureOps .verified).isDefEq P) 2
        ((natOpEquations 0 v.name).map fun eq =>
          (Expr.substConst0 v.name e eq.1, Expr.substConst0 v.name e eq.2)) = .ok true
  byteOpArmH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {e : Expr}
      {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → (C.store s).decCI c = some (.defnInfo v e hint) →
    byteOpNames.contains v.name = true → e.hasFvar = false →
    pa.byteOpArmH V.wk V c s = .ok ((), s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkByteOp (pureOps .verified) P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok ()
  divModPinH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
      {inl : Handle × Handle} {c : CInfoH} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → InlineOK (C.store s) inl.1 inl.2 → (C.store s).decCI c = some (.defnInfo v e hint) →
    natDivModNames.contains v.name = true → e.hasFvar = false → resolves P e = true → PinsNoStr pins →
    pa.divModPinH pins pst inl V.wk V c s = .ok (pst', s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkDivModPin (pureOps .verified) pins P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok ()
  ofListGateH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
      {inl : Handle × Handle} {c : CInfoH} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint},
    EnvWF P → KOK P P V s → InlineOK (C.store s) inl.1 inl.2 → (C.store s).decCI c = some (.defnInfo v e hint) →
    ofListGateNames.contains v.name = true → e.hasFvar = false → resolves P e = true → PinsNoStr pins →
    pa.ofListGateH pins pst inl V.wk V c s = .ok (pst', s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkOfListGate (pureOps .verified) pins P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok ()
  reducePinH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {x : Handle}
      {e : Expr},
    EnvWF P → KOK P P V s → (C.store s).decCI c = some (.axiomInfo v) → (C.store s).decodeE x = some e →
    reduceOpNames.contains v.name = true → e.hasFvar = false →
    pa.reducePinH V.wk V c x s = .ok ((), s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkReducePin (pureOps .verified) P ⟨.axiomInfo v :: P.consts, P.tables⟩ v.name e = .ok ()
  strGateBeforeH : ∀ {P : Env} {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
      {inl : Handle × Handle} {x : DeclH} {d : Declaration},
    EnvWF P → KOK P P V s → InlineOK (C.store s) inl.1 inl.2 → (C.store s).decD x = some d →
    PinsNoStr pins →
    pa.strGateBeforeH pins pst inl V.wk V x s = .ok (pst', s') →
      KOK P P V s' ∧ (C.store s).Ext (C.store s') ∧
      (declStoresString d = true → checkStrCertPin (pureOps .verified) pins P = .ok ())

/-- `quotAtH` grows the store. -/
def QuotGrows : Prop :=
  ∀ {st st' : Store} {k : QuotKind} {cv : CValH} {c : CInfoH}, st.WF →
    quotAtH st k cv = some (c, st') → Kept.Grows st st'

/-- **LINK: the cold checks.** -/
theorem theCold_spec (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (pa : PinArms C)
    (hpa : PinArmsSpec C KOK pa) (hqg : QuotGrows) : ColdSpec C KOK (theCold C pa) where
  closedH := fun hwf hd hrun => closedH_eq hwf hd hrun
  hasFvarH := fun hwf hd => hasFvarH_eq hwf hd
  allLPDefinedH := fun hwf hd hps hrun => allLPDefinedH_eq hwf hps hd hrun
  nodupH := fun hwf hps => nodupH_eq hwf hps
  constsResolveH := fun hwf hok hR hd hrun => constsResolveH_eq hwf hok hR rfl rfl hd hrun
  litShapeOkH := fun {st} {_} {cv} {v} {b} _ _ hv hrun => by
    have h := litShapeOkH_eq (st := st) (cv := cv) hv
    simp only [theCold] at hrun
    rw [h] at hrun
    exact (Option.some.inj hrun).symm
  stdAxiomOkH := fun hwf hok hv hrun => by
    simp only [theCold, Option.some.injEq] at hrun
    rw [← hrun]; exact stdAxiomOkH_eq_pure hok hv
  trustCompilerOkH := fun hwf hok hv hrun => by
    simp only [theCold, Option.some.injEq] at hrun
    rw [← hrun]; exact trustCompilerOkH_eq_pure hok hv
  ofReduceAxOkH := fun hwf hok hv hrun => by
    simp only [theCold, Option.some.injEq] at hrun
    rw [← hrun]; exact ofReduceAxOkH_eq_pure hok hv
  quotPinHitH := fun {st} {k} {cv} {v} {b} _ hv hrun => by
    have h := quotPinHitH_eq (st := st) (cv := cv) hv k
    simp only [theCold] at hrun
    rw [h] at hrun
    exact (Option.some.inj hrun).symm
  quotPredsOkH := fun {st} {V} {env} {k} {b} _ hok hrun => by
    simp only [theCold, Option.some.injEq] at hrun
    rw [← hrun]; exact quotPredsOkH_eq hok k
  quotFormOkH := fun {st} {V} {env} {k} {cv} {v} {b} _ hok hv hrun => by
    have h := quotFormOkH_eq hok hv k
    simp only [theCold] at hrun
    rw [h] at hrun
    exact (Option.some.inj hrun).symm
  quotAtH := fun hwf hv hq => by
    simp only [theCold] at hq
    obtain ⟨w, _, hd⟩ := quotAtH_spec hwf hq
    exact ⟨hqg hwf hq, w, hd hv⟩
  natOpArmH := hpa.natOpArmH
  byteOpArmH := hpa.byteOpArmH
  divModPinH := hpa.divModPinH
  ofListGateH := hpa.ofListGateH
  reducePinH := hpa.reducePinH
  basisNamesOkH := fun {st} {x} {d} {b} _ hd hrun => by
    have h := basisNamesOkH_eq (st := st) hd
    simp only [theCold] at hrun
    rw [h] at hrun
    exact (Option.some.inj hrun).symm
  strGateBeforeH := hpa.strGateBeforeH
  strGateAfterH := fun {st} {V} {env} {x} {d} _ hV hd hrun hs => by
    simp only [theCold, StrGate.strGateAfterH, hd, hV.decode, hs, Bool.true_and] at hrun
    cases hg : strGateOk env
    · simp [hg] at hrun
    · rfl

/-- **LINK: the cold checks**, with `quotAtH_grows` in place of `QuotGrows`. -/
theorem theCold_spec' (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (pa : PinArms C)
    (hpa : PinArmsSpec C KOK pa) : ColdSpec C KOK (theCold C pa) :=
  theCold_spec C KOK pa hpa (fun hw hq => quotAtH_grows hw hq)

end ConLecheX86.Link
