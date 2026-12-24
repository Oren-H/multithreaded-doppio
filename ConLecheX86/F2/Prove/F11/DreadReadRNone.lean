import ConLecheX86.F2.Prove.F11.DreadReadAux
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code)

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_none {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 104 ≤ nd)
    (x : IArgs T ReadArgs) (R : SepProp) (ra : Int64) (t : MachineData) (σn : RState) (xn : KImg T.V) (φn : Nat)
    (rn : BitVec 64) :
    (cuts T nd x R ra t).Region ((readC T nd).Outcome 0 x R ra t) (.none σn xn φn rn) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hfix⟩, hst, hmR⟩ := hpre
  have hneed := hfix.need
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 104) (by lia)
  have hsr' : RdOK s.regs.rsp.toBitVec 112 := by rw [hsp]; exact hsr
  have hsw' : WrOK s.regs.rsp.toBitVec 112 := by rw [hsp]; exact hsw
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hwtop : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS]; exact hfix.racc.2.1
  simp only [NoneMem, IbRoom, Saved]
  rw [← hS]
  xrun hk
  xend
  have ht104 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom := hst.room
  have hrt := hst.rt
  have hrl := x.rl.isLt
  have hrsp := s.regs.rsp.toBitVec.isLt
  unfold readC
  rw [ibWC_outcome]
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σn xn φn x.rt ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmR, rfl, hst.rep, hst.geo, hst.acc, hst.ext, hst.φle, hst.ext_pk, Nat.le_refl _, hfix.room⟩ ?_
  · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
    rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have hsplitR : memRegion x.rt (x.rl.toNat - x.rt.toNat) =
        memRegion x.rt (rn.toNat - x.rt.toNat) ∗ memRegion rn (x.rl.toNat - rn.toNat) := by
      rw [show x.rl.toNat - x.rt.toNat = (rn.toNat - x.rt.toNat) + (x.rl.toNat - rn.toNat) by
        have := hroom.le2; lia, memRegion_split _ _ _ (by have := hroom.le2; lia)]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hroom.le2; have := x.rt.isLt; lia
    have e104 : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e96 : t.regs.rsp.toBitVec - 96#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e88 : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 40#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 48#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 56#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 64#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 72#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 80#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 88#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 96#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hS] at hm
    refine SepProp.Satisfies.drop_left (P := anyHeap) (SepProp.Satisfies.mono ?_ hm)
    simp only [IbRoom, readSig, readOut, XC, Nat.sub_self, memRegion_zero, sepConj_emp]
    rw [hsplitR, frameDown13 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia), e104, e96, e88, e80, e72, e64, e56, e48, e40, e32, e24, e16, e8, ht104]
    xent

theorem no_nMem_none (x : IArgs T ReadArgs) (t : MachineData) (ra : Int64) (R : SepProp) (x1 : KImg T.V)
    (φ1 : Nat) (rt1 b : BitVec 64) :
    NMem T x t ra R x1 φ1 rt1 b ⊢ NoneMem T x t ra R x1 φ1 rt1 b := by
  refine SepProp.entails_trans (Q := Saved ra t b ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗
    memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
    memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗ (b ↦₆₄ x.rt) ∗
    ((KCells T.V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 false ∗ IbRoom x.S x.rb rt1 x.rl ∗ XC x.a ∗
      memRegion x.rt (rt1.toNat - x.rt.toNat) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗ emp) ∗ R)) ?_ ?_
  · simp only [NMem, sepConj_emp]
    xent
  · simp only [NoneMem]
    iterate 10 apply sepConj_mono_right
    apply sepConj_mono_left
    iterate 6 apply sepConj_mono_right
    exact entails_anyHeap _

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
