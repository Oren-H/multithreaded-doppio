module

public import ConLecheX86.Hand.Own.Claim
public import ConLecheX86.Check.TwoStepStatement

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Hand.Own.Strong

open ConLeche ConLecheX86.Check ConLecheX86.Hand.Own.Claim

/-- **`AccPins` gives `PureAcceptsOwn`** when the pins decoded from `pb` are con-leche's pin list. -/
theorem pureAcceptsOwn_of_accPins {b pb : ByteArray}
    (hpins : PinsOwn pb) (h : AccPins b pb) : PureAcceptsOwn b := by
  unfold AccPins at h
  rw [hpins.pins] at h
  exact pureAcceptsOwn_of_accOwnAt (h hpins.noStr)

/-- **The claim at the call record without a pin buffer**: an ACCEPT, con-leche's plain checking function accepts the
input at con-leche's own prelude and at the pins decoded from the pin bytes `pb`; any other code, nothing. -/
def ClaimOwnT (pb : ByteArray) (a : Strong.CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → AccPins a.b pb

/-- **`ClaimOwnT pb` gives the statement's claim `Strong.ClaimAcc`** when the pins decoded from `pb` are con-leche's pin
list. -/
theorem claimAcc_of_claimOwnT {pb : ByteArray} (hpins : PinsOwn pb)
    {a : Strong.CallArgs} {c : BitVec 64} (h : ClaimOwnT pb a c) : Strong.ClaimAcc a c :=
  fun hc => pureAcceptsOwn_of_accPins hpins (h hc)

end ConLecheX86.Hand.Own.Strong
