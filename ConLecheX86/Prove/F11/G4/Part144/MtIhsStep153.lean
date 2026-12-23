import ConLecheX86.Prove.F11.G4.Part144.MtCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

/-! ## The next cell of the array -/

/-- One cell higher, as the address the region split produces. -/
theorem addr4_step (L : BitVec 64) (l : Nat) :
    L + BitVec.ofNat 64 (4 * l) + BitVec.ofNat 64 4 = L + BitVec.ofNat 64 (4 * (l + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2

/-- **The next cell leaves the array's junk region**: `[ihsA + 4 l, ihsA + 4 nF)` is the cell at `4 l` and
the region from `4 (l + 1)` up. An equality, so a goal can be rewritten with it before the write. -/
theorem region_cell_split (L : BitVec 64) (l nF : Nat) (hlt : l < nF) (hb : 4 * nF ≤ 2 ^ 64) :
    memRegion (L + BitVec.ofNat 64 (4 * l)) (4 * nF - 4 * l) =
      memRegion (L + BitVec.ofNat 64 (4 * l)) 4 ∗
        memRegion (L + BitVec.ofNat 64 (4 * (l + 1))) (4 * nF - 4 * (l + 1)) := by
  rw [show 4 * nF - 4 * l = 4 + (4 * nF - 4 * (l + 1)) from by omega,
    memRegion_split (L + BitVec.ofNat 64 (4 * l)) 4 (4 * nF - 4 * (l + 1)) (by omega), addr4_step]

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
