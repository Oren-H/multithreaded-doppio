import ConLecheX86.F2.Prove.F10.HoistKRR15bFlatC16
import ConLecheX86.F2.Prove.F10.HoistKRR15bMemC16
import ConLecheX86.F2.Prove.F10.HoistKRR15bFullC16
import ConLecheX86.F2.Prove.F10.HoistKRR15bRuleC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-- **The region `root`** (the roots of the expansion of `k`): by the root state, four lemmas. -/
theorem r_rootK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.root g im og w) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  by_cases h2 : im.fw.getD 24 0 = 2
  · by_cases h7 : im.fw.getD 27 0 = 0
    · by_cases hR : 1 ≤ R0Of x g - (dsCur x og w).length
      · exact x15b_root_C1K hk x R ra t g im og w ⟨h2, h7⟩ hR
      · exact x15b_root_C1nK hk x R ra t g im og w ⟨h2, h7⟩ hR
    · exact x15b_root_C2K hk x R ra t g im og w ⟨h2, h7⟩
  · exact x15b_root_ABK hk x R ra t g im og w h2

end ConLecheX86.F2.Prove.F10.HoistC16
