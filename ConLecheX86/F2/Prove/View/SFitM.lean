import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap

open Kraken.X64

open X86WP (XHost)

namespace ConLecheX86.F2.Prove.ViewM

variable [XHost]

theorem sfit_of_keptAccW {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} (hM : M.Is L) {S B : BitVec 64}
    {k : ConLecheX86.F2.Prove.View.KeptW} (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    S.toNat + 468 < 2 ^ 64 := by
  have hw : S.toNat + M.endB ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.1
  have hs := hM.small_le_endB
  unfold ConLecheX86.F2.Model.Layout.W_SMALL_MIN at hs
  omega

end ConLecheX86.F2.Prove.ViewM
