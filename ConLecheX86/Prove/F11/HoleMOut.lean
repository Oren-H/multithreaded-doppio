import ConLecheX86.Prove.F11.HoleMLib

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-- The grant below `r` as the three pushed words and the rest. -/
theorem grant3 (r : BitVec 64) {dd : Nat} (h : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗
        memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl]
  rw [region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia),
    show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 8 - 8 - 8 = dd - 24 by lia]

theorem P3_region (t : MachineData) {dd : Nat} (h : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    P3 t ∗ memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd := by
  rw [grant3 _ h hd]
  simp only [P3, sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))

variable [XHost]

end ConLecheX86.Prove.F11.Rfv.HoleM
