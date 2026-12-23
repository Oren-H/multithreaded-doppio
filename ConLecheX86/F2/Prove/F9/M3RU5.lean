import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.M4a.FrontLinks
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.U5

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link

namespace ConLecheX86.F2.Link

noncomputable abbrev theCheckerM3RU5 (L2 : Lim2) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat)
    (preB : ByteArray) : Parts :=
  theModelF2 L2 (knotBodiesF2 L2) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))) rd room cap preB Prep.prepH

/-- The declaration level's state of the U5 checker. -/
abbrev StMU5 (L2 : Lim2) : Type := DS (knotCoreF2 L2 (knotBodiesF2 L2))

end ConLecheX86.F2.Link
