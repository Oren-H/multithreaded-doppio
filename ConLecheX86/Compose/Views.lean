import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M4a.IfaceWholeFacts
import ConLecheX86.Compose.HostOf

open Kraken.X64

namespace ConLecheX86.Compose

open X86WP (XHost)
open ConLecheX86.Prove.F9.Top (TopModel topModelM3)
open ConLecheX86.Prove.F9.IfaceWhole (Outer IfaceWholeLaws ifaceWhole)

/-- **The parameters of the composition's views.** -/
structure Views where
  /-- the model's line reader, room test, capacity and prelude bytes (`theCheckerM3R`'s parameters) -/
  rd : ConLecheX86.Model.Parse.LineReader
  room : ConLecheX86.Model.Parse.Room
  cap : Nat
  preB : ByteArray
  /-- what `theCheckerM3R_pureAccepts` asks of them -/
  hrd : ConLecheX86.Model.Parse.ReaderSound rd
  hcap1 : 1 ≤ cap
  hcap2 : cap ≤ 2 ^ 32
  WL : ∀ [XHost], ConLecheX86.Prove.View.WholeLaws
  /-- the areas outside the reduction state (pins, F11, the parser's): their families' view -/
  O : ∀ [XHost], Outer

theorem Views.L (V : Views) : IfaceWholeLaws V.rd V.room V.cap V.preB :=
  ConLecheX86.Link.IfaceWholeFacts.ifaceWholeLaws V.rd V.room V.cap V.preB

variable [XHost] (V : Views)

/-- **The declaration level's interface** on the whole-state view. -/
def Views.I : ConLecheX86.Prove.F9.Decl.Iface := ifaceWhole V.O V.L

/-- **The model's top theorem** at the declaration interface. -/
def Views.M : TopModel := topModelM3 V.I rfl V.hrd V.hcap1 V.hcap2

/-- **The knot's view** at the whole view. -/
def Views.K7 : ConLecheX86.Prove.F7.KView :=
  ConLecheX86.Prove.F7.KView.withEnv (ConLecheX86.Prove.View.wholeKView V.WL)

/-- **The knot of the model** (what `knotCore m3Bodies` runs). -/
def Views.Knot : ConLecheX86.Model.EnvV → Nat → Bool → ConLecheX86.Model.KnotH :=
  ConLecheX86.Prove.F7.theKnot ConLecheX86.Model.m3Bodies

end ConLecheX86.Compose
