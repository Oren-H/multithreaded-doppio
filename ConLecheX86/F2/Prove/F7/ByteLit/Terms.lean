import ConLecheX86.F2.Model2.Copy1

open ConLeche ConLecheX86.Model

noncomputable section

namespace ConLecheX86.F2.Prove.F7.ByteLit

/-- The terms `Array.mk.{0} UInt8`, `List.cons.{0} UInt8`, `UInt8.ofNat` and `List.nil.{0} UInt8`. -/
def byteTermsHF2 : RM (Handle × Handle × Handle × Handle) := do
  let mk0 ← Red.constZF2 arrayMkName
  let u8 ← Red.const0F2 uint8Name
  let cons ← Red.constZF2 listConsName
  let ofNat ← Red.const0F2 uint8OfNatName
  let nil0 ← Red.constZF2 listNilName
  let mkU ← Red.mkAppF2 mk0 u8
  let consU ← Red.mkAppF2 cons u8
  let nilU ← Red.mkAppF2 nil0 u8
  pure (mkU, consU, ofNat, nilU)

/-- The list of the bytes `xs`, built from the back onto `nilU`. -/
def byteFoldHF2 (consU ofNat nilU : Handle) (xs : List UInt8) : RM Handle :=
  xs.foldrM (init := nilU) fun x e => do
    let l ← Red.mkEF2 (.natLit x.toNat)
    let y ← Red.mkAppF2 ofNat l
    let a ← Red.mkAppF2 consU y
    Red.mkAppF2 a e

/-- **The builder is its eight fixed terms, then the fold over the bytes.** -/
theorem byteLitDataHF2_eq (b : ByteArray) :
    Red.byteLitDataHF2 b = (do
      let t ← byteTermsHF2
      let tail ← byteFoldHF2 t.2.1 t.2.2.1 t.2.2.2 b.data.toList
      Red.mkAppF2 t.1 tail) := by
  unfold Red.byteLitDataHF2 byteTermsHF2 byteFoldHF2
  simp only [bind_assoc, pure_bind]

end ConLecheX86.F2.Prove.F7.ByteLit

end
