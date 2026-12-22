module

public import ConLecheX86.M4a.Front
public import ConLecheX86.Hand.M4a.ModelLinkR

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Builtin ConLecheX86.Model.Pins

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- **LINK of the front** at the marking model's views. -/
theorem frontH_okR (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Parse.ReaderSound rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStream rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) (hInitS : ∀ n st, C.store (init n st) = st) (hInit : InitOK C KOK init) :
    FrontOKR C K indArm (frontH C rd room cap preB prep init) KOK :=
  frontH_ok K indArm hcap1 hcap2 hrd hPG hPrep hInitS hInit

end ConLecheX86.Link
