import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.M4a.Real

open Kraken.X64

namespace ConLecheX86.Prove.F9.Top

open ConLecheX86.Check

/-- **The model side at the working model**: any declaration-level view whose parts are `theCheckerM3R rd room cap
preB` gives a `TopModel`. -/
def topModelM3 (I : ConLecheX86.Prove.F9.Decl.Iface) {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
    (_hP : I.P = ConLecheX86.Model.theCheckerM3R rd room cap preB)
    (_hrd : ConLecheX86.Model.Parse.ReaderSound rd) (_hcap1 : 1 ≤ cap) (_hcap2 : cap ≤ 2 ^ 32) : TopModel where
  I := I

end ConLecheX86.Prove.F9.Top
