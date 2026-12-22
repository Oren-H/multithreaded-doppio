module

public import ConLecheX86.M4a.Arms
public import ConLecheX86.M4a.Walks
public import ConLecheX86.M4a.Pinned
public import ConLecheX86.M4a.StrGate

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

structure PinArms (C : CoreI) where
  natOpArmH : Wk → EnvV → CInfoH → WM C.CS Unit
  byteOpArmH : Wk → EnvV → CInfoH → WM C.CS Unit
  divModPinH : List NatOpPinSet → Pins.PinSt → Handle × Handle → Wk → EnvV → CInfoH → WM C.CS Pins.PinSt
  ofListGateH : List NatOpPinSet → Pins.PinSt → Handle × Handle → Wk → EnvV → CInfoH → WM C.CS Pins.PinSt
  reducePinH : Wk → EnvV → CInfoH → Handle → WM C.CS Unit
  strGateBeforeH : List NatOpPinSet → Pins.PinSt → Handle × Handle → Wk → EnvV → DeclH → WM C.CS Pins.PinSt

/-- **The cold checks.** -/
def theCold (C : CoreI) (pa : PinArms C) : ColdI C where
  closedH := closedH
  hasFvarH := hasFvarH
  allLPDefinedH := allLPDefinedH
  nodupH := nodupH
  constsResolveH := constsResolveH
  unresolvedH := fun st wk strOk h => unresolvedExitH st (wk.get .sorryAxName) strOk h
  litShapeOkH := fun st _ cv => litShapeOkH st cv
  stdAxiomOkH := fun st _ V cv => some (stdAxiomOkH st V cv)
  trustCompilerOkH := fun st _ V cv => some (trustCompilerOkH st V cv)
  ofReduceAxOkH := fun st _ V cv => some (ofReduceAxOkH st V cv)
  quotPinHitH := quotPinHitH
  quotPredsOkH := fun st _ V k => some (quotPredsOkH st V k)
  quotFormOkH := fun st _ V k cv => quotFormOkH st V k cv
  quotAtH := quotAtH
  natOpArmH := pa.natOpArmH
  byteOpArmH := pa.byteOpArmH
  divModPinH := pa.divModPinH
  ofListGateH := pa.ofListGateH
  reducePinH := pa.reducePinH
  basisNamesOkH := basisNamesOkH
  strGateBeforeH := pa.strGateBeforeH
  strGateAfterH := StrGate.strGateAfterH

end ConLecheX86.Model
