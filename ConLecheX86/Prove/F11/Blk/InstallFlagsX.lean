import ConLecheX86.Prove.F11.Blk.InstallView

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IPfx

/-- Bits 32..36 of a word, as `NameFlagsX` reads them, are its flag number `flagNumW`. -/
theorem iflx_flagX (w : BitVec 64) : (w >>> 32).toNat % 32 = flagNumW w := by
  unfold flagNumW
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end ConLecheX86.Prove.F11.Blk.IPfx
