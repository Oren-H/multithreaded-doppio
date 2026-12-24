import ConLecheX86.Hand.Prove.Lpu2.TopSpec
import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.Hand.Prove.Lpu2.SubsetC
import ConLecheX86.Hand.Lp.Used2Grow
import ConLecheX86.F2.Prove.F9.LpCall
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp)
open ConLecheX86.Hand.Lp (usedN usedN_spec allLP_of_usedN LpInvU DictOK Claim Claim2 LpInv2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells UArgsOK UPost lpuSetC tOff tWords wpS_callU)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

variable [XHost]

/-! ## Memory lemmas -/

omit [XHost] in
/-- The result register after a call, as a lemma: the kernel then compares no state records. -/
theorem afterCall_noMem_rax (s s' : MachineData) : (afterCall s s').noMem.regs.rax = s'.regs.rax := rfl

omit [XHost] in
/-- The second result register after a call. -/
theorem afterCall_noMem_rdx (s s' : MachineData) : (afterCall s s').noMem.regs.rdx = s'.regs.rdx := rfl

omit [XHost] in
theorem anyAbs {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem split3 {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 24) hlo, e24]
  have s1 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s2 := memRegion_split (r - 24#64 + BitVec.ofNat 64 8) 8 8 (by lia)
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : r - BitVec.ofNat 64 24 = r - 24#64 := rfl
  rw [e1, e2] at s2
  rw [e1, s2] at s1
  rw [e0, s1]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8)]

omit [XHost] in
/-- The memory at the call of `lp_go`: the callee's cells and the frame. -/
theorem go_mem {x : NArgs} {S B L r a1 a2 a3 c bx b12 : BitVec 64} {g : BitVec 32} {aws : List (BitVec 64)}
    {h : Handle} {R : SepProp} :
    (a1 ↦₆₄ c) ∗ (a2 ↦₆₄ bx) ∗ (a3 ↦₆₄ b12) ∗ memRegion r 8 ∗ (NCells x S B L g aws r ∗ R) ⊢
    LpCells ⟨S, B, x.st, x.us, L, x.pv, x.A, aws, g, x.lo, x.lim, h⟩ aws r ∗
      ((a1 ↦₆₄ c) ∗ (a2 ↦₆₄ bx) ∗ (a3 ↦₆₄ b12) ∗ memRegion r 8 ∗ ((S + 928#64) ↦₆₄ x.A) ∗ R) := by
  simp only [LpCells, NCells]
  xent

omit [XHost] in
/-- The memory at the return of `all_lparams_defined` (after the pops): the callee's cells and the frame back into
the cells at the entry's `rsp` = `r + 24`. -/
theorem ret_mem {x : NArgs} {S B L r c bx b12 : BitVec 64} {g : BitVec 32} {aws0 aws : List (BitVec 64)}
    {h : Handle} {R : SepProp} (hlo : x.lo.toNat + 24 ≤ (r + 24#64).toNat) :
    LpCells ⟨S, B, x.st, x.us, L, x.pv, x.A, aws0, g, x.lo, x.lim, h⟩ aws r ∗
      (((r + 24#64) ↦₆₄ c) ∗ ((r + 16#64) ↦₆₄ bx) ∗ ((r + 8#64) ↦₆₄ b12) ∗ memRegion r 8 ∗
        ((S + 928#64) ↦₆₄ x.A) ∗ R) ⊢
    ((r + 24#64) ↦₆₄ c) ∗ (NCells x S B L g aws (r + 24#64) ∗ R) := by
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))) ?_
  have e8 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [LpCells, NCells]
  rw [split3 hlo, e8, e16, e24]
  xent

omit [XHost] in
/-- The stack area below the three pushed words, split for the return cell of a call. -/
theorem split_call {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo ((r - 24#64).toNat - lo.toNat) =
      memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e32 : (r - 32#64).toNat = r.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have ea : r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_below (lo := lo) (r := r - 24#64) (n := 8) (by lia), ea, e24, e32]
  congr 2

omit [XHost] in
/-- The stack area below a frame's base `r`, split for the return cell of a call. -/
theorem split_call0 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (lo := lo) (r := r) (n := 8) h, e8]

omit [XHost] in
/-- The pad's cell given up as a region of 8 bytes. -/
theorem padW {X Y : SepProp} {a v : BitVec 64} : X ∗ ((a ↦₆₄ v) ∗ Y) ⊢ X ∗ (memRegion a 8 ∗ Y) :=
  SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.entails_refl _))

omit [XHost] in
/-- The memory at the return after a leaf call below the three pushed words: the three words and the call's
return cell back into the stack area of `allLPN`'s cells at the entry's `rsp` = `r`. -/
theorem ret_cells {x : NArgs} {S B L r v0 v1 v2 v3 : BitVec 64} {g : BitVec 32} {aws : List (BitVec 64)}
    {X : SepProp} (hlo : x.lo.toNat + 32 ≤ r.toNat) :
    (r ↦₆₄ v0) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      ((X86WP.Heap.pointsToWords32 B x.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO L x.pv ∗
        ((S + 56#64) ↦₆₄ x.lim) ∗ ((S + 532#64) ↦₃₂ g) ∗ ((S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* aws) ∗
        memRegion x.lo ((r - 32#64).toNat - x.lo.toNat) ∗ X) ⊢
    (r ↦₆₄ v0) ∗ (NCells x S B L g aws r ∗ X) := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  simp only [NCells]
  rw [split3 (lo := x.lo) (r := r) (by lia), split_call (lo := x.lo) (r := r) (by lia)]
  xent

end ConLecheX86.Hand.Prove.Lpu2.Top
