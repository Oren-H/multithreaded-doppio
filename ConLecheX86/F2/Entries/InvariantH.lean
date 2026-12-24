import ConLecheX86.F2.Entries.Bridge
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F9.ClCheckCapE
import ConLecheX86.F2.Prove.F9.ClCheckCapE

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Entries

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

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

end ConLecheX86.F2.Entries
