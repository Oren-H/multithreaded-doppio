import ConLecheX86.Prove.F5.InstLiftGoREntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

/-- The cells decode: the values decode. -/
theorem il_vsOK {st : Store} {cs : List (BitVec 32)} (h : ∀ c ∈ cs, (st.decodeE c.toNat).isSome) :
    VsOK st (valsOf cs) := by
  intro i hi
  simp only [valsOf, List.getElem_toArray, List.getElem_map]
  exact h _ (List.mem_reverse.mp (List.getElem_mem _))

/-- The top eight bytes of a region below `q`. -/
theorem il_top8 {q : BitVec 64} {D : Nat} (h : 8 ≤ D) (hD : D < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 D) D =
      memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (D - 8)) (D - 8) :=
  region_top_split h hD

/-- **The frame of a compound arm as one region again**. -/
theorem il_region5 (r : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) dd =
      memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗
        (memRegion r 8 ∗ memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40))))) := by
  rw [il_top8 (q := r + 40#64) (by lia) hd, show r + 40#64 - 8#64 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [il_top8 (q := r + 32#64) (D := dd - 8) (by lia) (by lia), show r + 32#64 - 8#64 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [il_top8 (q := r + 24#64) (D := dd - 8 - 8) (by lia) (by lia),
    show r + 24#64 - 8#64 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [il_top8 (q := r + 16#64) (D := dd - 8 - 8 - 8) (by lia) (by lia),
    show r + 16#64 - 8#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [il_top8 (q := r + 8#64) (D := dd - 8 - 8 - 8 - 8) (by lia) (by lia),
    show r + 8#64 - 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 8 - 8 - 8 - 8 - 8 = dd - 40 := by lia
  have ea : r - BitVec.ofNat 64 (dd - 8 - 8 - 8 - 8 - 8) = r + 40#64 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, e]

variable [XHost]

end ConLecheX86.Prove.F5.InstLift.Go
