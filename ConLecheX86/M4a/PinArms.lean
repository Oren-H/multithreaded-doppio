module

public import ConLecheX86.M4a.Cold
public import ConLecheX86.M4a.NatPins
public import ConLecheX86.M4a.ByteOps
public import ConLecheX86.M4a.StrGate

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def thePinArms (C : CoreI) : PinArms C where
  natOpArmH := fun _ V ci => NatPins.natOpArmH C V ci ci.cv.name
  byteOpArmH := fun _ V ci => ByteOps.byteOpArmH C V ci ci.cv.name
  divModPinH := fun pins pst inl _ V ci => NatPins.checkDivModPinH C pins pst inl V ci ci.cv.name
  ofListGateH := fun pins pst inl _ V ci => StrGate.ofListGateH C pins pst inl V ci ci.cv.name
  reducePinH := fun _ V ci x => NatPins.checkReducePinH C V ci ci.cv.name x
  strGateBeforeH := fun pins pst inl _ V r => StrGate.strGateBeforeH C pins pst inl V r

end ConLecheX86.Model
