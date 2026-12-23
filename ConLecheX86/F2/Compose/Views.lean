import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Compose.Views
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.M5.RenumReader
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3

open Kraken.X64

namespace ConLecheX86.F2.Compose

open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws ifaceWhole)

structure Views where
  L2 : Lim2
  /-- the model's line reader, room test, capacity and prelude bytes -/
  rd : ConLecheX86.Model.Parse.LineReader
  room : ConLecheX86.Model.Parse.Room
  cap : Nat
  preB : ByteArray
  hrd : ConLecheX86.Link.Renum.ReaderLinks rd
  hcap1 : 1 ≤ cap
  hcap2 : cap ≤ 2 ^ 32
  /-- the laws of the knot's view at the whole view -/
  WL : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws L2
  /-- the areas outside the reduction state -/
  O : ∀ [XHost], Outer L2

variable [XHost] (V : Views)

/-- **The knot's view** at the whole view. -/
def Views.K7 : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.wholeKView V.WL)

/-- **The knot of the model**: `KnotWc.Km V.L2`, the knot that `knotCoreF2 V.L2 (knotBodiesF2 V.L2)` runs. -/
noncomputable def Views.Knot : ConLecheX86.Model.EnvV → Nat → Bool → ConLecheX86.Model.KnotH :=
  ConLecheX86.F2.Prove.Head.headKnot V.L2 ConLecheX86.F2.Prove.Head.wmF (ConLecheX86.F2.Prove.Head.dqF V.L2)

end ConLecheX86.F2.Compose
