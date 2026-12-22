module

public import ConLecheX86.M4a.Concrete
public import ConLecheX86.Hand.Model.ResolveMark

@[expose] public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Model.Arms

/-- **The working model, every part chosen** (the reduction bodies, the pinned arms, the reader, the room
test, the capacity, the prelude's bytes and the preparation as parameters). -/
def theModelR (mkB : EnvV → Bodies) (pa : PinArms (knotCore mkB)) (rd : Parse.LineReader)
    (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)) : Parts :=
  thePartsR (knotCore mkB) (theCold (knotCore mkB) pa) (indArmHR (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep knotInit)

end ConLecheX86.Model
