module

public import ConLecheX86.M4a.NatPins
public import ConLecheX86.M4a.EnvTest

@[expose] public section

namespace ConLecheX86.Model.ByteOps

open ConLeche ConLecheX86.Model.NatPins

variable (C : CoreI)

def byteEqsH (N : Name) (c value' : Handle) : WM C.CS (List (Handle × Handle)) :=
  natEqsH.go C c value' (byteOpEquations 0 N)

/-- **The check of a certified byte array operation** (`checkByteOp`): `V` is the view before the insertion, `ci` the
definition's record, `c` its name's handle. -/
def byteOpArmH (V : EnvV) (ci : CInfoH) (c : Handle) : WM C.CS Unit := do
  let N ← nameOf C c
  if ← envTestH C V (fun env => byteOpGuard env N && byteOpTowerOk env N) then
    match ci with
    | .defnInfo cv value' _ =>
      if cv.lps.isEmpty then
        if ← isExpr C cv.type (byteOpTy N) then
          let eqs ← byteEqsH C N c value'
          if ← certifyEqsH C V 3 eqs then pure () else exitW .decline
        else exitW .decline
      else exitW .decline
    | _ => exitW .exhausted
  else exitW .decline

end ConLecheX86.Model.ByteOps
