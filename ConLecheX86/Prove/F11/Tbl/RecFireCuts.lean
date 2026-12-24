import ConLecheX86.Prove.F11.Tbl.RecFireModel
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.StreamRO
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.Prove.F11.Tbl.RecFire

/-! ## Small facts -/

theorem take2_sat {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ ROCells R ∗ Q) :
    m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q)) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take h1)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take h2))) ?_
  xent

theorem give2_sat {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q))) :
    m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  xent

theorem ro_acc [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (hin : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := hin
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hacc.1.sub _ _ (by lia)
    · exact ih hacc.2 hc

theorem u32_toNat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem sub_trunc (x y : BitVec 64) :
    (if x.ult y = true then 0#64 else x - y) = BitVec.ofNat 64 (x.toNat - y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  split
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    simp only [BitVec.toNat_ofNat]; lia
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- **The frame**: the stack area below the return cell at `t`, the 40 bytes of locals at `t - 72` and the four
pushed words. -/
theorem frame9 {lo t : BitVec 64} (h : lo.toNat + 72 ≤ t.toNat) :
    memRegion lo (t.toNat - lo.toNat) = memRegion (t - 72#64) 40 ∗ (memRegion (t - 32#64) 8 ∗
      (memRegion (t - 24#64) 8 ∗ (memRegion (t - 16#64) 8 ∗ (memRegion (t - 8#64) 8 ∗
        memRegion lo ((t - 72#64).toNat - lo.toNat))))) := by
  have hr := t.isLt
  have s1 := memRegion_split (t - 72#64) 40 32 (by decide)
  have s2 := memRegion_split (t - 32#64) 8 24 (by decide)
  have s3 := memRegion_split (t - 24#64) 8 16 (by decide)
  have s4 := memRegion_split (t - 16#64) 8 8 (by decide)
  have e2 : t - 72#64 + BitVec.ofNat 64 40 = t - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t - 32#64 + BitVec.ofNat 64 8 = t - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t - 24#64 + BitVec.ofNat 64 8 = t - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t - 16#64 + BitVec.ofNat 64 8 = t - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2] at s1
  rw [e3] at s2
  rw [e4] at s3
  rw [e5] at s4
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  have e8 : t.toNat - 72 - lo.toNat = (t - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 72) h, e8, show BitVec.ofNat 64 72 = 72#64 from rfl, s1, s2, s3, s4]
  simp only [sepConj_assoc]

/-- The 40 bytes of locals as five words. -/
theorem locals5 (r : BitVec 64) :
    memRegion r 40 = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
      (memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8))) := by
  have s1 := memRegion_split r 8 32 (by decide)
  have s2 := memRegion_split (r + 8#64) 8 24 (by decide)
  have s3 := memRegion_split (r + 16#64) 8 16 (by decide)
  have s4 := memRegion_split (r + 24#64) 8 8 (by decide)
  have e2 : r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 16#64 + BitVec.ofNat 64 8 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 24#64 + BitVec.ofNat 64 8 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2] at s2
  rw [e3] at s3
  rw [e4] at s4
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [s1, show r + BitVec.ofNat 64 8 = r + 8#64 from rfl, s2, s3, s4]

/-- The last 16 bytes of the locals. -/
theorem locals2 (r : BitVec 64) : memRegion (r + 24#64) 16 = memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
  have s4 := memRegion_split (r + 24#64) 8 8 (by decide)
  have e4 : r + 24#64 + BitVec.ofNat 64 8 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e4] at s4
  simp only [Nat.reduceAdd] at s4
  exact s4

def fbOf (nlev np : Nat) : Nat := 8 * ((2 + 2 * ((nlev + 1) / 2) + 1 + np + 1) / 2)

theorem fireBytes_eq (lvls ps : List Handle) : fireBytes (.nested lvls ps) = fbOf lvls.length ps.length := rfl

/-- The pad after the levels: one `0` when their count is odd. -/
def pad1 (nlev : Nat) : List (BitVec 32) := List.replicate (nlev % 2) 0#32

/-- The pad after the pins: one `0` when `1 + npins` is odd. -/
def pad2 (np : Nat) : List (BitVec 32) := List.replicate ((np + 1) % 2) 0#32

/-! ## The cuts -/

variable [XHost] (T : TierI)

def w0Of (nlev : Nat) : BitVec 64 := BitVec.ofNat 64 nlev <<< 32 ||| 1#64

/-- The return cell and the four pushed words, the locals at `r`. -/
def Saved (t : MachineData) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec)

end ConLecheX86.Prove.F11.Tbl.RecFire
