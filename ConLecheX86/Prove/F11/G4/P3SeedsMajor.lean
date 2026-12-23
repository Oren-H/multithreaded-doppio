import ConLecheX86.Prove.F11.G4.P3Seeds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO wpS_tmaj tm8
  msRO_cons msRO_append mr8 frame9)

variable [XHost] (T : TierI)

omit [XHost] in
/-- A KEY slot of 24 bytes and the slots after it. -/
theorem slot_split (k : BitVec 64) (c : Nat) (h : 24 * (c + 1) ≤ 2 ^ 64) :
    memRegion k (24 * (c + 1)) = memRegion k 4 ∗ memRegion (k + 4#64) 4 ∗ memRegion (k + 8#64) 8 ∗
      memRegion (k + 16#64) 4 ∗ memRegion (k + 20#64) 4 ∗ memRegion (k + 24#64) (24 * c) := by
  rw [show 24 * (c + 1) = 4 + (4 + (8 + (4 + (4 + 24 * c)))) by omega]
  rw [memRegion_split k 4 _ (by omega), memRegion_split (k + BitVec.ofNat 64 4) 4 _ (by omega),
    memRegion_split (k + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 8 _ (by omega),
    memRegion_split (k + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8) 4 _ (by omega),
    memRegion_split (k + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 4 _
      (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
