import ConLecheX86.Hand.Own.PinText
import ConLecheX86.Compose.ValuePrelude
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Hand.Own.PinTextText
import ConLecheX86Text.Version37

open Kraken.X64

namespace ConLecheX86.Hand.Own.PinCarve.V4

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check
open ConLecheX86.Hand.Own.Weak (pnA)
open ConLecheX86.Hand.Own.PinConst (pnLen pnLenA)
open ConLecheX86.Hand.Own.PinText (pnWords pins3 pinB)

/-- **The text's `.rodata`, split at the pin block**, which ends it. -/
theorem hsplit :
    ConLecheX86.Text.Version37.rodata =
      (ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad) ++ blockDirs pnWords ++ [] := by
  rw [List.append_nil, ← ConLecheX86.Hand.Own.PinText.body_eq, List.append_assoc]
  rfl

section Host

variable [Host] {code : Program} {k0 k1 : Nat}

/-- **The length word, out of the text's image without spending it.** -/
theorem len_keep (hro : Code ConLecheX86.Text.Version37.rodata k1)
    (hdata : ∀ d ∈ ConLecheX86.Text.Version37.rodata, isInstrDir d = false) :
    textImage code ConLecheX86.Text.Version37.rodata k0 k1 ⊢
      (pnLenA ↦₆₄ᵣ BitVec.ofNat 64 pnLen) ∗ textImage code ConLecheX86.Text.Version37.rodata k0 k1 :=
  PinCarve.len_keep hro hdata hsplit

/-- **The length word is readable at a call's host.** -/
theorem len_rdOK (hro : Code ConLecheX86.Text.Version37.rodata k1)
    (hdata : ∀ d ∈ ConLecheX86.Text.Version37.rodata, isInstrDir d = false) {a : CallArgs} {t : MachineData} :
    @RdOK (ConLecheX86.Engine.xhostOf code ConLecheX86.Text.Version37.rodata k0 k1 a t) pnLenA 8 :=
  PinCarve.len_rdOK hro hdata hsplit

end Host

end ConLecheX86.Hand.Own.PinCarve.V4
