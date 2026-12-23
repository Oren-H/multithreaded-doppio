import ConLecheX86.Hand.Own.TopStrong

open Kraken.X64

open X86WP.Heap X86WP.Heap.SepProp
open Kraken.X64.SysV Kraken.X64.Stack

namespace ConLecheX86.Hand.Own.StrongTie

open ConLecheX86.Check ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells
open ConLecheX86.Hand.Own.PinConst ConLecheX86.Hand.Own.TopStrong

/-- **The pin image of a text whose pin bytes are `pnLen` bytes**, from the text's two image facts. -/
theorem pinImage_of_tie {P : ByteArray} {code ro : Program} (hs : P.size = pnLen)
    (hdup : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      textImage code ro k0 k1 ⊢ pointsToBytesRO pnA (bytesOf P) ∗ textImage code ro k0 k1)
    (hin : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      ∀ x, V2.InBlock pnA pnLen x → V2.ImageSet code ro k0 k1 x) :
    PinImage P code ro := by
  refine ⟨hs, hdup, ?_⟩
  intro _ k0 k1 hc0 hc1
  rw [hs]
  exact hin k0 k1 hc0 hc1

/-- **The two-call form at `CallInE` gives the statement of the two calls**, at a text whose pin bytes are `pnLen` bytes
that decode to con-leche's pin list. -/
theorem twoStep_of_tie {P : ByteArray} {code ro : Program} (hs : P.size = pnLen)
    (hpins : ConLecheX86.Hand.Own.Claim.PinsOwn P)
    (hdup : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      textImage code ro k0 k1 ⊢ pointsToBytesRO pnA (bytesOf P) ∗ textImage code ro k0 k1)
    (hin : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      ∀ x, V2.InBlock pnA pnLen x → V2.ImageSet code ro k0 k1 x)
    (hT : TwoStepOwnW CallInE code ro) : Strong.TwoStepStatementOf code ro :=
  twoStepStatementOf_of_W (pinImage_of_tie hs hdup hin) hpins hT

end ConLecheX86.Hand.Own.StrongTie
