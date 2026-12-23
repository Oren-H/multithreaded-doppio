import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Lvl.Zeroness
import ConLecheX86.M3a.IotaRead
import ConLecheX86.M3b.Runs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7

/-! ## The model's never-zero read and the zero-ness class -/

/-- **`zeronessNeverD` on a handle that decodes**: the answer `(zeronessOf l).isNever`, the state unchanged. -/
theorem zeronessNeverD_ok {σ : RState} {u : Handle} {l : Level} (h : σ.store.decodeL u = some l) :
    Red.zeronessNeverD u σ = .ok ((Level.zeronessOf l).isNever, σ) := by
  unfold Red.zeronessNeverD Red.decL
  rm_simp [Red.readS, h]

/-- The model's Bool is the test `zclass l = 0`. -/
theorem isNever_iff_zclass (l : Level) :
    (Level.zeronessOf l).isNever = true ↔ ConLecheX86.Prove.Lvl.Zeroness.zclass l = 0 :=
  (ConLecheX86.Prove.Lvl.Zeroness.zclass_eq_zero_iff l).symm

/-- **The code's test of the answer**: the low half of `rax = zclass l` is 0 exactly when the model's Bool is
`true`. -/
theorem low32_zclass_eq_zero_iff (l : Level) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass l)) = 0#32 ↔
      (Level.zeronessOf l).isNever = true := by
  rw [isNever_iff_zclass]
  have hle := ConLecheX86.Prove.Lvl.Zeroness.zclass_le l
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
    omega
  · intro h
    rw [h]
    rfl

/-! ## The call -/

section Call

variable (V : KView) [XHost]

end Call

end ConLecheX86.Prove.F7
