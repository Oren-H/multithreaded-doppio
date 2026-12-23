import ConLecheX86.F2.Prove.F11.Iota.ParamsOkICuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open_if_ns ConLecheX86.Prove.F11 ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Blk

variable [XHost] (T : TierI) (nd : Nat)

theorem r_types {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.ParamsOk.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts T nd a R ra t).Region ((paramsOkIC32 T nd).Outcome 0 a R ra t) (.types i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hargsT, haccT, hb, hsi⟩, hr9, hiT, hr8, hcx, hmod⟩ := hpre
  obtain ⟨h14, h15, ⟨hregs, ho32⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargsT
  obtain ⟨hka, hra, ⟨hbacc, hSacc⟩, harea⟩ := id haccT
  have hbacc' : RdOK a.a.b.bb (8 * a.a.b.bw.length) := hbacc
  have htop := hb.top
  have hbnd := hb.bnd
  have hnT := hb.nT
  have hnC := hb.nC
  rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  case h.hf =>
    rename_i hnz
    have hi : i < a.a.nT := by
      have h0 := beq_eq_false_iff_ne.1 hnz
      rcases Nat.lt_or_ge i a.a.nT with hc | hc
      · exact hc
      · exfalso; apply h0; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    obtain ⟨cv, caps, hci, hty⟩ := hb.ty hi
    have hil : i < a.a.block.length := by have := hb.ln; omega
    have hin : CInfoH.indInfo cv caps ∈ a.a.block := List.mem_of_getElem? hci
    have hlv : LiveE a.σ.store cv.type := (hregs.2.2.2.2.2.2.2.cv _ hin).1.2
    have ht32 : @LT.lt Nat instLTNat cv.type (2 ^ 32) := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlv
    xrun hk
    have hix : (s.regs.r8.toBitVec + 16#64 - a.a.b.bb).toNat / 8 = a.a.o + 1 + 4 * i + 2 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hix]
    xcut (.tele i 0 cv.type coreWalkFuel cv.type)
    case pre =>
      refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, hsi⟩, hr9, hi, hr8, hcx,
        hmod, ?_, ?_, hlv, ConLecheX86.Prove.F11.WalkPureAux.lt_fuel ht32, by omega, ⟨cv, caps, hci, rfl⟩, ?_⟩
      · rfl
      · have h8 : (s.regs.r8.toBitVec + 16#64 - a.a.b.bb).toNat % 8 = 0 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.b.bw.getD (a.a.o + 1 + 4 * i + 2) 0#64 >>>
          (8 * ((s.regs.r8.toBitVec + 16#64 - a.a.b.bb).toNat % 8))))).toNat = cv.type
        rw [h8, Nat.mul_zero, BitVec.ushiftRight_zero]
        simp only [BitVec.toNat_setWidth]; omega
      · intro r h; simpa using h
    case mem =>
      rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
      xsep hm
    case meas =>
      show (a.a.nT - i - 1) * 2 ^ 33 + 2 ^ 17 + 1 + cv.type < (a.a.nT - i) * 2 ^ 33 + 2 ^ 17
      omega
  case ht.h.h =>
    rename_i hz _ _
    have hi : i = a.a.nT := by
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    subst hi
    xcut (.ctors 0)
    case pre =>
      refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, hsi⟩, Nat.zero_le _, ?_, ?_,
        ?_⟩
      · rw [Nat.add_zero]; exact hr8
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (s.regs.r9.toBitVec >>> 16)))).toNat =
          a.a.hw.toNat / 2 ^ 16 % 2 ^ 16 - 0
        rw [hr9]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        omega
      · rw [Nat.add_zero]; exact hmod
    case mem =>
      rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
      xsep hm
    case meas =>
      show a.a.nC - 0 < (a.a.nT - a.a.nT) * 2 ^ 33 + 2 ^ 17
      omega

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
