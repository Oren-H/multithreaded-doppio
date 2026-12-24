module

public import ConLecheX86.M4a.Final
public import ConLecheX86.M4a.Front
public import ConLecheX86.M4a.ColdLink
public import ConLecheX86.M4b.Arm
public import ConLecheX86.M3k.Core
public import ConLecheX86.M3k.Caches
public import ConLecheX86.M5.PrepLink
public import ConLecheX86.M5.Grows
public import ConLecheX86.M4a.PinArmsLink

@[expose] public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Model.Arms

/-- The knot's first state at a store and the input's length (S_IN_LEN, cl_check's byte count of the input;
the prelude is not in it): every memo empty, the memo tables' sizes from the length. -/
def knotInit (n : Nat) (st : Store) : RState := RState.init st n

/-- **The working model, every part chosen** (the reduction bodies, the pinned arms, the reader, the room
test, the capacity, the prelude's bytes and the preparation as parameters). -/
def theModel (mkB : EnvV → Bodies) (pa : PinArms (knotCore mkB)) (rd : Parse.LineReader)
    (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)) : Parts :=
  theParts (knotCore mkB) (theCold (knotCore mkB) pa) (indArmH (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep knotInit)

/-- **The working model on M5's reader and preparation** (`rdScan`, `prepH`). -/
def theCheck (mkB : EnvV → Bodies) (pa : PinArms (knotCore mkB)) (room : Parse.Room) (cap : Nat)
    (preB : ByteArray) : Parts :=
  theModel mkB pa Parse.rdScan room cap preB Prep.prepH

def theChecker (mkB : EnvV → Bodies) (room : Parse.Room) (cap : Nat) (preB : ByteArray) : Parts :=
  theCheck mkB (thePinArms (knotCore mkB)) room cap preB

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

/-- **The knot's first state meets `InitOK`** at `KOKB` (nothing open, `KOK` and `LOK` with the openings' question on),
at the flag the entry state has itself, at every length. -/
theorem knotInit_okL (mkB : EnvV → Bodies) :
    InitOK (knotCore mkB) (KOKB (RState.init (Store.empty 0) 0).strict) knotInit :=
  fun {_} {_} {_} hctx hwf hok hV hres => KOKB.initLen hctx hwf hok hV hres HeadEnv.empty HeadEnv.empty.view (Kept.envExt_refl Kept.Facts.empty.storedT)

/-- **THE TOP THEOREM of M4a, every part chosen.** The pin arms' spec is at `KOKB`, the invariant `knotCore_spec` gives the core. -/
theorem theModel_pureAccepts {mkB : EnvV → Bodies} (hA : ArmsOK mkB) {pa : PinArms (knotCore mkB)}
    (hpa : PinArmsSpec (knotCore mkB) (KOKB true) pa) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Parse.ReaderSound rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStream rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) {b pb : ByteArray}
    (h : checkWith (theModel mkB pa rd room cap preB prep) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore mkB)} {rs : List DeclH},
      frontH (knotCore mkB) rd room cap preB prep knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b := by
  have hC := knotCore_spec (b := true) hA nofun
  have hK := theCold_spec' (knotCore mkB) (KOKB true) pa hpa
  exact theParts_pureAccepts (knotCore mkB) (theCold (knotCore mkB) pa)
    (indArmH (knotCore mkB) (theCold (knotCore mkB) pa))
    (frontH (knotCore mkB) rd room cap preB prep knotInit) hC hK (Ind.indArmH_ok hC hK)
    (frontH_ok _ _ hcap1 hcap2 hrd hPG hPrep (fun _ _ => rfl) (knotInit_okL mkB)) h hpins

/-- **THE TOP THEOREM of M4a on M5's reader and preparation**: the reader's soundness (`rdScan_sound`), the
parse's growth (`parseStream_grows`) and L-PREP (`prepH_link`) discharged. -/
theorem theCheck_pureAccepts {mkB : EnvV → Bodies} (hA : ArmsOK mkB) {pa : PinArms (knotCore mkB)}
    (hpa : PinArmsSpec (knotCore mkB) (KOKB true) pa) {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theCheck mkB pa room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore mkB)} {rs : List DeclH},
      frontH (knotCore mkB) Parse.rdScan room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theModel_pureAccepts hA hpa hcap1 hcap2 Parse.rdScan_sound
    (fun hwf hp => Parse.parseStream_grows hwf hp)
    (fun hwf hp hpre hds => Prep.prepH_link hwf hpre hds hp) h hpins

/-- **THE TOP THEOREM of M4a**: an `accept` of the working model `theChecker` on the input `b` (any pin
buffer `pb`) is `ConLecheX86.Check.PureAccepts b`, for any reduction bodies meeting M3's link (`ArmsOK`),
any room test and prelude, and a capacity `1 ≤ cap ≤ 2^32`. -/
theorem theChecker_pureAccepts {mkB : EnvV → Bodies} (hA : ArmsOK mkB) {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theChecker mkB room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore mkB)} {rs : List DeclH},
      frontH (knotCore mkB) Parse.rdScan room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theCheck_pureAccepts hA (thePinArms_spec (knotCore_spec hA nofun)) hcap1 hcap2 h hpins

end ConLecheX86.Link
