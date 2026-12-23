import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link

namespace ConLecheX86.F2.Link

/-- R copy of `theCheckerM3RU5` with the marking resolve step. -/
noncomputable abbrev theCheckerM3RU5R (L2 : Lim2) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat)
    (preB : ByteArray) : Parts :=
  theModelRF2 L2 (knotBodiesF2 L2) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))) rd room cap preB Prep.prepH

/-- R copy of `theCheckerM3RAtU5` with the marking resolve step. -/
noncomputable abbrev theCheckerM3RAtU5R (L2 : Lim2) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat)
    (preB : ByteArray) (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS) : Parts :=
  theModelAtRF2 L2 (knotBodiesF2 L2) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))) rd room cap preB Prep.prepH
    init

/-- R copy of `basisOkM3RU5_stable` with the marking resolve step. -/
theorem basisOkM3RU5_stableR (L2 : Lim2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} {σ σ' : StMU5 L2} {r : DeclH} (hx : σ.core.store.Ext σ'.core.store)
    (hd : (σ.core.store.decD r).isSome)
    (h : (theCheckerM3RU5R L2 rd room cap preB).basisOk σ' r = some true) :
    (theCheckerM3RU5R L2 rd room cap preB).basisOk σ r = some true := by
  have e : basisNamesOkH σ'.core.store r = basisNamesOkH σ.core.store r := BasisExt.basisNamesOkH_ext hx hd
  change basisNamesOkH σ'.core.store r = some true at h
  change basisNamesOkH σ.core.store r = some true
  rw [← e]; exact h

end ConLecheX86.F2.Link
