import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Compose.FrPost.FrontEnvE

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Compose.PinsM

variable [XHost]

def pinAddr (a : CallArgs) (g : (MMi a).I.G) : BitVec 64 := g.o.1.1.p

/-- `E` and the pins' address is the call's. -/
def PinE (E : ∀ a : CallArgs, (MMi a).I.G → Prop) (a : CallArgs) (g : (MMi a).I.G) : Prop :=
  E a g ∧ pinAddr a g = a.pins

def pinArea (a : CallArgs) (g : (MMi a).I.G) : BitVec 64 := g.o.1.1.W

/-- `PinE E` and the pin area is at its layout place `W' + W_PN`. -/
def PinE2 (E : ∀ a : CallArgs, (MMi a).I.G → Prop) (a : CallArgs) (g : (MMi a).I.G) : Prop :=
  PinE E a g ∧ pinArea a g = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN

abbrev ERec2 : ∀ a : CallArgs, (MMi a).I.G → Prop :=
  PinE2 (fun a => ConLecheX86.F2.Compose.FrPost.FrontEnvE.E a)

end ConLecheX86.F2.Compose.PinsM
