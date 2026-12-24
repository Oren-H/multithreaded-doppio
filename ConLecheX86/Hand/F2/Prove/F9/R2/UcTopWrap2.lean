import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Mech.CallRoom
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

namespace UcTopWrap2

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_wrap2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hW : Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.wrap2 gen aws f) := by
  xenter hk
  obtain ⟨hfr, hent, hcls, hlen, hfl⟩ := hpre
  obtain ⟨hsp, hbp, h12, hbx, h14, h15, hdf, hkept⟩ := id hfr
  obtain ⟨hargsT, haccT, hal16, hretT⟩ := id hent
  obtain ⟨h14t, h15t, hdi, himg, henv, hnode, hHn, hHw, hHs, hSL, halx, hstlx, hlim, hroom, hA, hfx⟩ :=
    id hargsT
  obtain ⟨hsacc, heacc, hrH, hr56, hw532, hr928, hwA, harea⟩ := id haccT
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hsp40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [← hsp]; exact split1 (by rw [hsp, hsp40]; lia)
  have hwr := memo_wrap hlen
  rw [← h14s] at hw532 hr928
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
  rw [hsplit, ← h14s, ← h15s]
  xrun hk
  xcallHe hW with (⟨aws, x.A, gen⟩ : Walk.Wrap.WrapArgs) (frame := Fw)
  case Fw =>
    exact StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
      FuelCell s.regs.r14.toBitVec f ∗ LitCell s.regs.r14.toBitVec x.lr ∗
      ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ UFrame R ra t
  case hd => lia
  case hmem =>
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp, hsp40]; lia
  case hdf => exact hdf
  case hargs => exact ⟨hlen, hA⟩
  case hacc =>
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hwA, hw532, hr928⟩
  case hstk =>
    simp only [Reg64s.get64]
    have := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
    exact StackArea.guard (slack := 0) this (by have := this.1; lia)
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' _
    simp only [Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcut (.go2 1#32 (clearStamps aws) f)
    · exact ⟨⟨hsp, hbp, h12, hbx, h14, h15, rfl, hkept⟩, hent, hcls, (length_clearStamps _).trans hlen, hwr.1 _ _ (by decide), hwr.2.1, hfl⟩
    · simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
      rw [hsplit, ← h14s, ← h15s]
      xsep hm

end UcTopWrap2

end ConLecheX86.F2.Prove.F9.Uc.R2.Top
