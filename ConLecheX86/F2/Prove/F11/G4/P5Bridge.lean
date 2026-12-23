import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.M3c.Iface
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.M3c

namespace ConLecheX86.F2.Prove.F11.G4.P5
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

theorem mkAppH_internE (T : TierI) (f a : Handle) :
    mkAppHF2 f a = @internEF2 RState T.I (.app f a) := by
  rw [F2.Prove.F11.tier_internE]
  rfl

end ConLecheX86.F2.Prove.F11.G4.P5
