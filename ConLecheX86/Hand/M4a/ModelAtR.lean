module

public import ConLecheX86.M4a.ModelAt
public import ConLecheX86.Hand.M4a.FinalR
public import ConLecheX86.Hand.M4a.FrontR
public import ConLecheX86.Hand.M4b.ArmR
public import ConLecheX86.Hand.M3k.MarkOK

@[expose] public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Model.Arms

/-- **The marking working model, every part chosen except the front's first state.** -/
def theModelAtR (mkB : EnvV → Bodies) (pa : PinArms (knotCore mkB)) (rd : Parse.LineReader)
    (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH))
    (init : Nat → Store → (knotCore mkB).CS) : Parts :=
  thePartsR (knotCore mkB) (theCold (knotCore mkB) pa) (indArmHR (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep init)

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

/-- **M4a's top theorem for the marking model, generic in the front's first state.** -/
theorem theModelAt_pureAcceptsR {mkB : EnvV → Bodies} (hA : ArmsOK mkB) {pa : PinArms (knotCore mkB)}
    (hpa : PinArmsSpec (knotCore mkB) (KOKB true) pa) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)}
    {init : Nat → Store → (knotCore mkB).CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Parse.ReaderSound rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStream rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) (hInitS : ∀ n st, (knotCore mkB).store (init n st) = st)
    (hInit : InitOK (knotCore mkB) (KOKB true) init) {b pb : ByteArray}
    (h : checkWith (theModelAtR mkB pa rd room cap preB prep init) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore mkB)} {rs : List DeclH},
      frontH (knotCore mkB) rd room cap preB prep init b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b := by
  have hC := knotCore_spec (b := true) hA nofun
  have hK := theCold_spec' (knotCore mkB) (KOKB true) pa hpa
  have hM : MarkOK (knotCore mkB) (KOKB true) := knotCore_markOK mkB
  exact theParts_pureAcceptsR (knotCore mkB) (theCold (knotCore mkB) pa)
    (indArmHR (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep init) hC hK hM (Ind.indArmH_okR hC hK hM)
    (frontH_okR _ _ hcap1 hcap2 hrd hPG hPrep hInitS hInit) h hpins

end ConLecheX86.Link
