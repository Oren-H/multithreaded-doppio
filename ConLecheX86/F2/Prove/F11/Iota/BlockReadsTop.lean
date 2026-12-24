import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.BlockReadsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (IArgs ISig ibC ibWC IGeom IbRoom IbRoomOK IbRoomAcc IAt TierI)

namespace ConLecheX86.F2.Prove.F11.Iota.BlockReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.BlockReads

variable (T : TierI)

/-- Eight bytes off the top of a stack area. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

/-- The function's seven frame words at the top of the stack area. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      memRegion (r - 56#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e : ∀ c : Nat, c ≤ 56 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have s1 := split8 (lo := lo) (r := r) (by omega)
  have s2 := split8 (lo := lo) (r := r - 8#64) (by rw [e 8 (by omega)]; omega)
  have s3 := split8 (lo := lo) (r := r - 16#64) (by rw [e 16 (by omega)]; omega)
  have s4 := split8 (lo := lo) (r := r - 24#64) (by rw [e 24 (by omega)]; omega)
  have s5 := split8 (lo := lo) (r := r - 32#64) (by rw [e 32 (by omega)]; omega)
  have s6 := split8 (lo := lo) (r := r - 40#64) (by rw [e 40 (by omega)]; omega)
  have s7 := split8 (lo := lo) (r := r - 48#64) (by rw [e 48 (by omega)]; omega)
  rw [show r - 8#64 - 8#64 = r - 16#64 by bv_omega] at s2
  rw [show r - 16#64 - 8#64 = r - 24#64 by bv_omega] at s3
  rw [show r - 24#64 - 8#64 = r - 32#64 by bv_omega] at s4
  rw [show r - 32#64 - 8#64 = r - 40#64 by bv_omega] at s5
  rw [show r - 40#64 - 8#64 = r - 48#64 by bv_omega] at s6
  rw [show r - 48#64 - 8#64 = r - 56#64 by bv_omega] at s7
  rw [s1, s2, s3, s4, s5, s6, s7]

variable [XHost]

theorem r_entry {k : Nat} (hk : XInfixAt BlockReads.code k) (CV : CrecV T) (nd : Nat) (D : OD)
    (a : IArgs T BR) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T CV nd D a R ra t).Region ((blockReadsC T CV nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hD⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi⟩, hrep, hφt, hlim, hneed, hroom⟩, hw⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  simp only [blockReadsC, sigBR]
  delta ibKW ibWC ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame7 h56]
  simp only [IbRoom]
  rw [← h14]
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact hra.2.1
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hw944
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hjn : a.a.j0 + a.a.cs.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos a.a.cs.length with h0 | h0
    · rw [h0, ← hdi]; exact BitVec.isLt _
    · have := hD.2.2.2.2.2.1 h0; have := hD.2.2.2.1; omega
  xcut (.loop ⟨0, a.σ, a.x, a.φ⟩)
  case pre =>
    refine ⟨⟨?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hD, ?_, ?_,
      hrep, igeom_refl T _, rfl, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩, Nat.zero_le _, ?_⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
    · show s.regs.rdi.toBitVec.toNat = _; omega
    · show (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec).toNat = _
      rw [BitVec.toNat_add, hdi, hsi]; exact Nat.mod_eq_of_lt hjn
    · rfl
  case mem =>
    simp only [LoopMem, IbRoom, pointsToWords64_nil, emp_sepConj]
    have e1 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := by bv_omega
    have e2 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e3 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e4 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have e5 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have e6 : s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 := by bv_omega
    have e7 : s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
    simp only [e1, e2, e3, e4, e5, e6]
    rw [h14] at hm
    rw [← hbx, ← hbp, ← h12, ← h13]
    xsep hm
  case meas =>
    have := (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec).isLt
    omega

end ConLecheX86.F2.Prove.F11.Iota.BlockReads
