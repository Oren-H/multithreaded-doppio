import ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
import ConLecheX86.Compose.Bridge.FrPreSplit3H
import ConLecheX86.F2.Prove.F1.Rn.ParseC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.ClCheck (zbytes zbytes_split)
open ConLecheX86.Prove.F1.Rn (TabCells TabAcc tabAt tabLen zeroTab)
open ConLecheX86.F2.Prove.F1.Rn (zeroTabs)

namespace ConLecheX86.F2.Compose.Bridge.FrPreRn

/-- **The bytes of the renumbering tables are the three tables of zeros.** -/
theorem rnZ_tabs (W : BitVec 64) : ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RnZ W = TabCells W zeroTabs := by
  have z (k : Nat) : ConLecheX86.Prove.Store.pointsToWords32 (tabAt W k) zeroTab = zbytes (tabAt W k) 4194304 := by
    unfold zeroTab
    exact ConLecheX86.Compose.Bridge.FrPreSplit3H.sw32_zero (tabAt W k) 1048576
  have a1 : W + 54525952#64 + BitVec.ofNat 64 4194304 = tabAt W 2 := by
    rw [BitVec.add_assoc]; rfl
  have a2 : tabAt W 2 + BitVec.ofNat 64 4194304 = tabAt W 3 := by
    unfold tabAt; rw [BitVec.add_assoc]; rfl
  unfold ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RnZ TabCells zeroTabs
  simp only [z]
  rw [show (12582912 : Nat) = 4194304 + (4194304 + 4194304) from rfl, zbytes_split, a1, zbytes_split, a2]
  rfl

end ConLecheX86.F2.Compose.Bridge.FrPreRn
