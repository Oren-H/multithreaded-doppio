module

public import ConLecheX86.M4a.Concrete
public import ConLecheX86.M3a.WhnfCoreLink
public import ConLecheX86.M3b.Final
public import ConLecheX86.M3c.Link

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **The reduction bodies of the working model**: M3a's whnfCore, M3c's whnf, M3b's infer and inferIO,
M3c's defeq, at the view `fe`. -/
def m3Bodies (fe : EnvV) : Bodies where
  whnfCore := fun eager k c => whnfCoreBodyH fe eager k c
  whnf := M3c.whnfBodyH fe
  infer := inferB fe
  inferIO := inferIOB fe
  defeq := M3c.defeqBodyB fe

def theCheckerM3 (room : Parse.Room) (cap : Nat) (preB : ByteArray) : Parts :=
  theChecker m3Bodies room cap preB

/-- **The same checker at any line reader** `rd`: `theCheckerM3 = theCheckerM3R Parse.rdScan`. -/
def theCheckerM3R (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray) : Parts :=
  theModel m3Bodies (thePinArms (knotCore m3Bodies)) rd room cap preB Prep.prepH

theorem theCheckerM3_eq (room : Parse.Room) (cap : Nat) (preB : ByteArray) :
    theCheckerM3 room cap preB = theCheckerM3R Parse.rdScan room cap preB := rfl

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

theorem m3Bodies_ok : ArmsOK m3Bodies := fun {P env fe} henv =>
  { whnfCore := whnfCoreBodyH_spec P env fe henv
    whnf := M3c.whnfBodyH_spec henv
    infer := inferB_link henv
    inferW := fun eager k hk => BodySpecW.of_infer (inferB_link henv eager k hk)
    inferIO := inferIOB_link henv
    defeq := M3c.defeqBodyB_spec henv }

/-- **THE TOP THEOREM of the working model**: an `accept` of `theCheckerM3` on the input `b` (any pin
buffer `pb`, any room test, any prelude bytes) is `ConLecheX86.Check.PureAccepts b`, for a capacity
`1 ≤ cap ≤ 2^32`. -/
theorem theCheckerM3_pureAccepts {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theCheckerM3 room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3Bodies)} {rs : List DeclH},
      frontH (knotCore m3Bodies) Parse.rdScan room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theChecker_pureAccepts m3Bodies_ok hcap1 hcap2 h hpins

/-- **THE TOP THEOREM at any sound line reader**: an `accept` of `theCheckerM3R rd` is
`ConLecheX86.Check.PureAccepts b`, for a reader that returns only what the specification's line split gives
(`Parse.ReaderSound rd`) and a capacity `1 ≤ cap ≤ 2^32`. -/
theorem theCheckerM3R_pureAccepts {rd : Parse.LineReader} (hrd : Parse.ReaderSound rd) {room : Parse.Room}
    {cap : Nat} {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theCheckerM3R rd room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3Bodies)} {rs : List DeclH},
      frontH (knotCore m3Bodies) rd room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theModel_pureAccepts m3Bodies_ok (thePinArms_spec (knotCore_spec m3Bodies_ok nofun)) hcap1 hcap2 hrd
    (fun hwf hp => Parse.parseStream_grows hwf hp)
    (fun hwf hp hpre hds => Prep.prepH_link hwf hpre hds hp) h hpins

end ConLecheX86.Link
