module

public import ConLecheX86.M4a.Real

@[expose] public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Model.Arms

def theModelAt (mkB : EnvV → Bodies) (pa : PinArms (knotCore mkB)) (rd : Parse.LineReader)
    (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH))
    (init : Nat → Store → (knotCore mkB).CS) : Parts :=
  theParts (knotCore mkB) (theCold (knotCore mkB) pa) (indArmH (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep init)

theorem theModelAt_knotInit (mkB : EnvV → Bodies) (pa : PinArms (knotCore mkB)) (rd : Parse.LineReader)
    (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)) :
    theModelAt mkB pa rd room cap preB prep knotInit = theModel mkB pa rd room cap preB prep := rfl

/-- **The working model on M3's bodies, generic in the front's first state**: `theCheckerM3R` with that one argument free. -/
def theCheckerM3RAt (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (init : Nat → Store → (knotCore m3Bodies).CS) : Parts :=
  theModelAt m3Bodies (thePinArms (knotCore m3Bodies)) rd room cap preB Prep.prepH init

theorem theCheckerM3RAt_knotInit (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat)
    (preB : ByteArray) :
    theCheckerM3RAt rd room cap preB knotInit = theCheckerM3R rd room cap preB := rfl

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

theorem theModelAt_pureAccepts {mkB : EnvV → Bodies} (hA : ArmsOK mkB) {pa : PinArms (knotCore mkB)}
    (hpa : PinArmsSpec (knotCore mkB) (KOKB true) pa) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)}
    {init : Nat → Store → (knotCore mkB).CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Parse.ReaderSound rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStream rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) (hInitS : ∀ n st, (knotCore mkB).store (init n st) = st)
    (hInit : InitOK (knotCore mkB) (KOKB true) init) {b pb : ByteArray}
    (h : checkWith (theModelAt mkB pa rd room cap preB prep init) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore mkB)} {rs : List DeclH},
      frontH (knotCore mkB) rd room cap preB prep init b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b := by
  have hC := knotCore_spec (b := true) hA nofun
  have hK := theCold_spec' (knotCore mkB) (KOKB true) pa hpa
  exact theParts_pureAccepts (knotCore mkB) (theCold (knotCore mkB) pa)
    (indArmH (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep init) hC hK (Ind.indArmH_ok hC hK)
    (frontH_ok _ _ hcap1 hcap2 hrd hPG hPrep hInitS hInit) h hpins

theorem theCheckerM3RAt_pureAccepts {rd : Parse.LineReader} (hrd : Parse.ReaderSound rd)
    {room : Parse.Room} {cap : Nat} {preB : ByteArray} {init : Nat → Store → (knotCore m3Bodies).CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32)
    (hInitS : ∀ n st, (knotCore m3Bodies).store (init n st) = st)
    (hInit : InitOK (knotCore m3Bodies) (KOKB true) init) {b pb : ByteArray}
    (h : checkWith (theCheckerM3RAt rd room cap preB init) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3Bodies)} {rs : List DeclH},
      frontH (knotCore m3Bodies) rd room cap preB Prep.prepH init b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theModelAt_pureAccepts m3Bodies_ok (thePinArms_spec (knotCore_spec m3Bodies_ok nofun)) hcap1 hcap2 hrd
    (fun hwf hp => Parse.parseStream_grows hwf hp)
    (fun hwf hp hpre hds => Prep.prepH_link hwf hpre hds hp) hInitS hInit h hpins

theorem theCheckerM3RAt_pureAccepts_knotInit {rd : Parse.LineReader} (hrd : Parse.ReaderSound rd)
    {room : Parse.Room} {cap : Nat} {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32)
    {b pb : ByteArray} (h : checkWith (theCheckerM3R rd room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3Bodies)} {rs : List DeclH},
      frontH (knotCore m3Bodies) rd room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theCheckerM3RAt_pureAccepts hrd hcap1 hcap2 (fun _ _ => rfl) (knotInit_okL m3Bodies) h hpins

end ConLecheX86.Link
