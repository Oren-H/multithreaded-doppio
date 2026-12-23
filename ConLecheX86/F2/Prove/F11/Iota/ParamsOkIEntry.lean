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

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.ParamsOk.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T nd a R ra t).Region ((paramsOkIC32 T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hargsT, haccT⟩ := hpre
  obtain ⟨h14, h15, ⟨hregs, ho32⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hbacc, hSacc⟩, harea⟩ := id hacc
  have hb := BF.of hregs ho32
  obtain ⟨hS14, hdi, hsi, hn32, -, -, hbnd, -⟩ := id hregs
  have hSacc' : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [hS14]; exact hSacc
  have hbacc' : RdOK a.a.b.bb (8 * a.a.b.bw.length) := hbacc
  have htop := hb.top
  rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  rw [← hS14]
  have e8 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 8#64 = BitVec.ofNat 64 (8 * a.a.o) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  xrun hk
  rw [e8]
  xrun hk
  have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = a.a.o := by
    simp only [BitVec.toNat_setWidth]; omega
  rw [hidx]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.types 0)
  case pre =>
    refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, ?_⟩, rfl, Nat.zero_le _, ?_, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = a.a.nPd
      simp only [BitVec.toNat_setWidth]; omega
    · show (a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) + 8#64).toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * 0)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (a.a.b.bw.getD a.a.o 0#64)))).toNat =
        (a.a.b.bw.getD a.a.o 0#64).toNat % 2 ^ 16 - 0
      simp only [BitVec.toNat_setWidth]; omega
    · show _ = _
      rw [List.drop_zero]
  case mem =>
    rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl, ← hS14]
    xsep hm
  case meas =>
    have := hb.nT
    show (a.a.nT - 0) * 2 ^ 33 + 2 ^ 17 < 2 ^ 64
    omega

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
