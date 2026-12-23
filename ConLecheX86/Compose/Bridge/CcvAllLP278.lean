import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.Prove.F9.LpsNodupRO
import ConLecheX86.Prove.F9.ArmsBridgeEnv
import ConLecheX86.Compose.Bridge.CcvHlb278
import ConLecheX86.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Compose.Bridge.B14

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11
open ConLecheX86.Compose.Bridge.RfvK (keptOf keptOK_walk kept_walkLen kept_stamps)
open ConLecheX86.Compose.Bridge.WalkFuelK (ent_of_eq storeRest)
open ConLecheX86.Prove.F9.Arms (CcvI resZ pureChk calleeNeed)
open ConLecheX86.Prove.F9.Lp (names PsOK)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice
  resZ_of_toNat)
open ConLecheX86.Compose.Bridge.CcvHlb278 (q_of_sat)

namespace ConLecheX86.Compose.Bridge.CcvAllLP278

variable [XHost]

/-! ## 1. The halving: a read-only run of words is its read-only u32 halves -/

omit [XHost] in
/-- **The read-only sibling of the arms' `slice_split`**: a read-only run of 64-bit
words is the list's `n + 1` u32 halves followed by the trailing ones. An EQUALITY, so the entry and the return go
through it unchanged. -/
theorem sliceRO_split (a : BitVec 64) (sl : List (BitVec 64)) (n : Nat) (h : n + 1 ≤ 2 * sl.length) :
    (a ↦₆₄ᵣ* sl) = ((ConLecheX86.Prove.F9.pointsToWords32RO a (pvOf sl n)) ∗
      (ConLecheX86.Prove.F9.pointsToWords32RO (a + BitVec.ofNat 64 (4 * (n + 1))) (tailOf sl n))) := by
  have e := ConLecheX86.Prove.F9.words32RO_append a (pvOf sl n) (tailOf sl n)
  rw [pvOf_length h] at e
  rw [ConLecheX86.Compose.Bridge.B14.words64RO_halves, ← e]
  unfold pvOf tailOf
  rw [List.take_append_drop]

/-! ## 2. The transfer -/

end ConLecheX86.Compose.Bridge.CcvAllLP278
