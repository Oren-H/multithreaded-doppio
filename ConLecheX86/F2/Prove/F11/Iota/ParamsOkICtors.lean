import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIStep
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

theorem r_ctors {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.ParamsOk.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts T nd a R ra t).Region ((paramsOkIC32 T nd).Outcome 0 a R ra t) (.ctors j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hargsT, haccT, hb, hsi⟩, hjC, hr8, hcx, hmod⟩ := hpre
  obtain ⟨h14, h15, ⟨hregs, ho32⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargsT
  obtain ⟨hka, hra, ⟨hbacc, hSacc⟩, harea⟩ := id haccT
  have hbacc' : RdOK a.a.b.bb (8 * a.a.b.bw.length) := hbacc
  have htop := hb.top
  have hbnd := hb.bnd
  have hnT := hb.nT
  have hnC := hb.nC
  have hsr8 : RdOK s.regs.rsp.toBitVec 8 := by
    obtain ⟨hsr, -⟩ := harea.guard (slack := 0) (by omega)
    rw [hsp]; simpa using hsr
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  xrun hk
  case h.hf =>
    rename_i hnz
    have hj : j < a.a.nC := by
      have h0 := beq_eq_false_iff_ne.1 hnz
      rcases Nat.lt_or_ge j a.a.nC with hc | hc
      · exact hc
      · exfalso; apply h0; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    obtain ⟨cv, nPc, nF, Ty, hc, h3, h32⟩ := hb.ctor hj
    have hix : (s.regs.r8.toBitVec + 24#64 - a.a.b.bb).toNat / 8 = a.a.o + 1 + 4 * (a.a.nT + j) + 3 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (s.regs.r8.toBitVec + 24#64 - a.a.b.bb).toNat % 8 = 0 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hV : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.b.bw.getD ((s.regs.r8.toBitVec + 24#64 - a.a.b.bb).toNat / 8) 0#64 >>>
        (8 * ((s.regs.r8.toBitVec + 24#64 - a.a.b.bb).toNat % 8))))).toNat = nPc := by
      rw [hix, h8, Nat.mul_zero, BitVec.ushiftRight_zero]; simp only [BitVec.toNat_setWidth]; omega
    xrun hk
    case h.h.hf.h.h =>
      rename_i heq
      have hpe : nPc = a.a.nPd := by
        have := congrArg BitVec.toNat heq
        rw [hV, hsi] at this; exact this
      xcut (.ctors (j + 1))
      case pre =>
        refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, hsi⟩, hj, ?_, ?_,
          MAt.ct_go T hmod hc hpe⟩
        · show (s.regs.r8.toBitVec + 32#64).toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * (a.a.nT + (j + 1)))
          rw [BitVec.toNat_add, hr8]; simp only [BitVec.toNat_ofNat]; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = a.a.nC - (j + 1)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case mem =>
        rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
          IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
        xsep hm
      case meas =>
        show a.a.nC - (j + 1) < a.a.nC - j
        omega
    case ht.h.h =>
      rename_i hne _
      have hpn : nPc ≠ a.a.nPd := by
        intro he
        have : BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.b.bw.getD ((s.regs.r8.toBitVec + 24#64 - a.a.b.bb).toNat / 8) 0#64 >>>
            (8 * ((s.regs.r8.toBitVec + 24#64 - a.a.b.bb).toNat % 8)))) = s.regs.rsi.toBitVec := by
          apply BitVec.eq_of_toNat_eq; rw [hV, hsi, he]
        rw [this, beq_self_eq_true] at hne; cases hne
      xend
      refine ret_ok T nd false (MAt.ct_no T hmod hc hpn) ?_ hdf ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
        rfl hrep hka hroom ?_
      · rw [hsp]
      · have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
        rw [hsp] at hm'
        xsep hm'
  case ht.h.h =>
    rename_i hz
    have hjn : j = a.a.nC := by
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    subst hjn
    xend
    refine ret_ok T nd true (MAt.recs T hmod hb) ?_ hdf ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
      rfl hrep hka hroom ?_
    · rw [hsp]
    · have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
      rw [hsp] at hm'
      xsep hm'

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
