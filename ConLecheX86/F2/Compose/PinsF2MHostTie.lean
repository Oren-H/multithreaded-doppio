import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Tables.FrAccImage
import ConLecheX86.Compose.FrPost.PinsAccEntry
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.Tabs
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F10.HoistSpecC16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj toNat_eq_add_sub)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytesRO)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (dirLen)

namespace ConLecheX86.F2.Compose.PinsM.HostTie

/-- **Bytes in the image are read-only cells of `RgKw`**: a run of `m` bytes from `p` in `ImageSet`. -/
theorem rgKw_ro_of_img [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {p : BitVec 64} {m : Nat}
    (h : ∀ j, j < m → ConLecheX86.Check.V2.ImageSet code ro k0 k1 ((p.toNat + j) % 2 ^ 64)) :
    ∀ x b, (x - p).toNat < m → RgKw code ro k0 k1 a x (.ro b) := by
  intro x b hx
  have hi : ConLecheX86.Check.V2.ImageSet code ro k0 k1 x.toNat := by
    rw [toNat_eq_add_sub x p]
    exact h _ hx
  exact ⟨Or.inr hi, trivial⟩

end ConLecheX86.F2.Compose.PinsM.HostTie
