import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.UcCode
open ConLecheX86.F2.Prove.F9.UcCodeR (code)
open ConLecheX86.Prove.Kit

namespace ConLecheX86.F2.Prove.F9.Uc.R2.Top
open ConLecheX86.F2.Prove.F9.Uc.Top ConLecheX86.F2.Prove.F9.Uc.R2.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

namespace UcTopWrap

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_wrap1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hW : Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.wrap1 gen aws f) := by
  xenter hk
  obtain ⟨hfr, hent, hns, hlen, hfl⟩ := hpre
  obtain ⟨hsp, hbp, h12, hbx, h14, h15, hdf, hkept⟩ := id hfr
  obtain ⟨hargsT, haccT, hal16, hretT⟩ := id hent
  obtain ⟨h14t, h15t, hdi, himg, henv, hnode, hHn, hHw, hHs, hSL, halx, hstlx, hlim, hroom, hA, hfx⟩ :=
    id hargsT
  obtain ⟨hsacc, heacc, hrH, hr56, hw532, hr928, hwA, harea⟩ := id haccT
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  rw [← h14s] at hw532 hr928
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
  rw [← h14s, ← h15s, ← hsp, split1 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe hW with (⟨aws, x.A, gen⟩ : Walk.Wrap.WrapArgs) (frame := Fw)
  case Fw =>
    exact StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      EnvCells s.regs.r14.toBitVec x.e ∗ FuelCell s.regs.r14.toBitVec f ∗ LitCell s.regs.r14.toBitVec x.lr ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs) ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ UFrame R ra t
  case hd => lia
  case hmem =>
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, emp_sepConj]
    xent
  case hal => xnormt; lia
  case hdf => exact hdf
  case hargs =>
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hlen, hA⟩
  case hacc =>
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hwA, hw532, hr928⟩
  case hstk =>
    simp only [Reg64s.get64]
    have hg : x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by lia
    exact StackArea.guard (slack := 0) harea8 hg
  case hend =>
    intro ra' a' s' hends hm'
    exact hends.elim
  case hret =>
    intro s' hres
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero, emp_sepConj] at hres ⊢
    xrun hk
    xcut (.go1 1#32 (clearStamps aws) f)
    · refine ⟨⟨by xn hsp, by xn hbp, by xn h12, by xn hbx, by xn h14, by xn h15, by xnormt; rfl,
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩⟩,
        hent, hns, (length_clearStamps _).trans hlen,
        (memo_wrap hlen).1 _ _ (by decide), (memo_wrap hlen).2.1, hfl⟩
    · simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
      rw [← h14s, ← h15s, ← hsp, split1 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
      xsep hm

end UcTopWrap

end ConLecheX86.F2.Prove.F9.Uc.R2.Top
