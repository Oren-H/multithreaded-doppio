import ConLecheX86.Hand.Own.StrongTie
import ConLecheX86.Hand.Own.PinBlock
import ConLecheX86.Prove.F1.Line

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open Kraken.X64.SysV Kraken.X64.Stack

namespace ConLecheX86.Hand.Own.StrongCarve

open ConLecheX86.Check ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells
open ConLecheX86.Hand.Own.PinConst ConLecheX86.Hand.Own.StrongTie
open ConLecheX86.Hand.Own.PinCarve (blockDirs wordBytes pins_keep pins_imageSet)
open ConLecheX86.Prove.F1 (bytesU bytesU_length)

/-- The model's bytes of a byte list, read back, are the list. -/
theorem bytesOf_bytesU (l : List (BitVec 8)) : bytesOf ⟨⟨bytesU l⟩⟩ = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bytesOf, bytesU, List.map_cons] at ih ⊢
    rw [ih]

/-- The text's pin bytes, as the model reads them: the first `pnLen` bytes of the block's words. -/
def blockBuf (ws : List Int64) : ByteArray := ⟨⟨bytesU ((wordBytes ws).take pnLen)⟩⟩

/-- **The pin tie of the block's words `ws` at the bytes `buf`**: the first `pnLen` bytes of the words are `buf`
(`bytes`), `buf` has `pnLen` bytes (`size`), the pin list decoded from `buf` is con-leche's (`pins`), and no term of
con-leche's pins has a string literal (`noStr`). -/
structure PinTie (ws : List Int64) (buf : List UInt8) : Prop where
  bytes : bytesU ((wordBytes ws).take pnLen) = buf
  size : buf.length = pnLen
  pins : ConLecheX86.Model.Pins.pinsOfBuf ⟨buf.toArray⟩ = ConLeche.natOpPinSets
  noStr : ConLecheX86.Model.PinsNoStr ConLeche.natOpPinSets

/-- **The pin cells, taken without spending the image**, in the form of `StrongTie`. -/
theorem dup_of_carve {code ro pre post : Program} {ws : List Int64}
    (hdata : ∀ d ∈ ro, isInstrDir d = false) (hsplit : ro = pre ++ blockDirs ws ++ post)
    (hn : pnLen ≤ (wordBytes ws).length) :
    ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      textImage code ro k0 k1 ⊢ pointsToBytesRO pnA (bytesOf (blockBuf ws)) ∗ textImage code ro k0 k1 := by
  intro _ k0 k1 _ hro
  rw [blockBuf, bytesOf_bytesU]
  exact pins_keep hro hdata hsplit pnLen hn

/-- **The pin cells' addresses are in the image set**, in the form of `StrongTie`. -/
theorem inImg_of_carve {code ro pre post : Program} {ws : List Int64}
    (hdata : ∀ d ∈ ro, isInstrDir d = false) (hsplit : ro = pre ++ blockDirs ws ++ post)
    (hn : pnLen ≤ (wordBytes ws).length) :
    ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      ∀ x, V2.InBlock pnA pnLen x → V2.ImageSet code ro k0 k1 x := by
  intro _ k0 k1 _ hro x hx
  obtain ⟨m, hm, rfl⟩ := hx
  exact pins_imageSet hro hdata hsplit pnLen hn m hm

section Tie

variable {ws : List Int64} {buf : List UInt8} (htie : PinTie ws buf)
include htie

/-- At a tied block the words have at least `pnLen` bytes. -/
theorem hn_of_tie : pnLen ≤ (wordBytes ws).length := by
  have h1 := congrArg List.length htie.bytes
  rw [bytesU_length, List.length_take, htie.size] at h1
  omega

/-- At a tied block the text's pin bytes are the tie's bytes. -/
theorem blockBuf_eq : blockBuf ws = ⟨buf.toArray⟩ :=
  congrArg (fun l : List UInt8 => (⟨l.toArray⟩ : ByteArray)) htie.bytes

/-- At a tied block the text's pin bytes are `pnLen` bytes. -/
theorem blockBuf_size : (blockBuf ws).size = pnLen := by
  rw [blockBuf_eq htie]
  exact htie.size

/-- At a tied block the pins decoded from the text's pin bytes are con-leche's pin list. -/
theorem blockBuf_pins : ConLecheX86.Hand.Own.Claim.PinsOwn (blockBuf ws) := by
  refine ⟨?_, htie.noStr⟩
  rw [blockBuf_eq htie]
  exact htie.pins

/-- **The statement of the two calls at a text that holds a tied pin block**, from the two-call form at `CallInE`. -/
theorem twoStep_of_carve {code ro pre post : Program}
    (hdata : ∀ d ∈ ro, isInstrDir d = false) (hsplit : ro = pre ++ blockDirs ws ++ post)
    (hT : TwoStepOwnW CallInE code ro) : Strong.TwoStepStatementOf code ro :=
  twoStep_of_tie (blockBuf_size htie) (blockBuf_pins htie) (dup_of_carve hdata hsplit (hn_of_tie htie))
    (inImg_of_carve hdata hsplit (hn_of_tie htie)) hT

end Tie

end ConLecheX86.Hand.Own.StrongCarve
