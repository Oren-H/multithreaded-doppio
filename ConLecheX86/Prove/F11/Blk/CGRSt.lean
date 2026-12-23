import ConLecheX86.Prove.F11.Blk.CGCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

omit [XHost] in
theorem mr4_split (a r : BitVec 64) (j n : Nat) (hr : r.toNat = j) (hj : j < n) (hn : 4 * n < 2 ^ 64) :
    memRegion (a + BitVec.ofNat 64 (4 * j)) (4 * (n - j)) =
      (memRegion (a + r * 4#64) 4 ∗ memRegion (a + BitVec.ofNat 64 (4 * (j + 1))) (4 * (n - (j + 1)))) := by
  rw [show 4 * (n - j) = 4 + 4 * (n - (j + 1)) by omega, memRegion_split _ 4 _ (by omega)]
  have e1 : a + BitVec.ofNat 64 (4 * j) = a + r * 4#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, hr]; omega
  have e2 : a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 = a + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  rw [e2, e1]

omit [XHost] in
theorem setWidth_code {r : BitVec 64} {n : Nat} (h : r.toNat = n) : BitVec.setWidth 32 r = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h]

end ConLecheX86.Prove.F11.Blk
