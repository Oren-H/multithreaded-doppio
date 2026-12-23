import ConLecheX86.F2.Entries.Bridge
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F9.ClCheckCapE
import ConLecheX86.F2.Prove.F9.ClCheckCapE

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Entries

/-- **U9's invariant at the hosts of a checked call**: `InvOf` with the hosts restricted to those that are of the
second call's shape AND of a checked call of the text. -/
def InvOfH [Host] (code ro : Program) (k0 k1 : Nat) (J : ∀ [XHost], CallArgs → SepProp) :
    CallArgs → List (BitVec 8) → Prop :=
  fun a w => w.length = a.wlen ∧ ∀ X : XHost, FoldHostOK X code ro k0 k1 a → @HostOf code ro X →
    (pointsToBytes a.work w ∗ pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ⊢ @J X a ∗ anyHeap)

/-- `InvOfH` gives the junction at a host of both kinds. -/
theorem pre_of_invOfH [Host] {code ro : Program} {k0 k1 : Nat} {J : ∀ [XHost], CallArgs → SepProp}
    {a : CallArgs} {w : List (BitVec 8)} (X : XHost) (hX : FoldHostOK X code ro k0 k1 a)
    (hH : @HostOf code ro X) (hI : InvOfH code ro k0 k1 J a w) :
    pointsToBytes a.work w ∗ pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ⊢
      @J X a ∗ anyHeap :=
  hI.2 X hX hH

/-- `SupportedIn` is monotone in the assertion. -/
theorem supportedIn_mono {Q : BitVec 64 → HeapCell → Prop} {P P' : SepProp} (h : P ⊢ P') :
    SupportedIn Q P ⊢ SupportedIn Q P' :=
  fun hh hp => ⟨h hh hp.1, hp.2.1, hp.2.2⟩

abbrev JP [XHost] {code ro : Program} {k0 k1 : Nat}
    (P : ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1) : CallArgs → SepProp :=
  JunctionF2 P.M P.E P.ElOK P.TierIn P.top P.B P.lo

/-- **The junction of parts given at every placed host of a checked call, at every host**: `JP` of the
parts at a host of a checked call where the text is placed at `k0 k1`; false elsewhere. -/
def JOfPartsC {code ro : Program} {k0 k1 : Nat}
    (S : ∀ [XHost] [HostOf code ro], ConLecheX86.Check.Code code k0 → ConLecheX86.Check.Code ro k1 →
      ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1) :
    ∀ [XHost], CallArgs → SepProp :=
  fun a => ∃∗ hH : HostOf code ro, ∃∗ hc : ConLecheX86.Check.Code code k0, ∃∗ hr : ConLecheX86.Check.Code ro k1,
    JP (@S _ hH hc hr) a

/-- At a placed host of a checked call, the parts' junction gives `JOfPartsC`. -/
theorem jOfPartsC_in {code ro : Program} [XHost] [hH : HostOf code ro] {k0 k1 : Nat}
    (S : ∀ [XHost] [HostOf code ro], ConLecheX86.Check.Code code k0 → ConLecheX86.Check.Code ro k1 →
      ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1)
    (hc : ConLecheX86.Check.Code code k0) (hr : ConLecheX86.Check.Code ro k1) (a : CallArgs) :
    JP (S hc hr) a ⊢ JOfPartsC S a :=
  fun _ hj => ⟨hH, hc, hr, hj⟩

/-- At a placed host of a checked call, `JOfPartsC` gives the parts' junction there. -/
theorem jOfPartsC_out {code ro : Program} [XHost] [HostOf code ro] {k0 k1 : Nat}
    (S : ∀ [XHost] [HostOf code ro], ConLecheX86.Check.Code code k0 → ConLecheX86.Check.Code ro k1 →
      ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1)
    (hc : ConLecheX86.Check.Code code k0) (hr : ConLecheX86.Check.Code ro k1) (a : CallArgs) :
    JOfPartsC S a ⊢ JP (S hc hr) a :=
  fun _ ⟨_, _, _, hj⟩ => hj

end ConLecheX86.F2.Entries
