import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersBase
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_cp {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T RMA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : GC T) :
    (cuts T nd a R ra t).Region ((rmIC T nd).Outcome 0 a R ra t) (.cp g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hrsi, hrdi, hrcx, hj,
    hrep, hgeo, hka, hφ, hφ_pk, hrtl, hroom⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, hK, hNP, -, -, -, hMS⟩ := id hSH
  have hrd : RdOK a.a.pa 72 := by
    have h := roAcc_rd hRacc hIh; rw [hl9] at h; exact h
  have hrm : RdOK (a.a.hdr.getD 6 0#64) (8 * (5 * a.a.p.k)) := by
    have h := roAcc_rd hRacc hIm; rw [hml] at h; exact h
  have hrl := a.rl.isLt
  have hrt72 : (a.rt + 72#64).toNat = a.rt.toNat + 72 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hwr : WrOK (a.rt + 72#64) (40 * a.a.p.k) :=
    hra.2.2.2.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hK' : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hK
  have hk32 := (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).isLt
  have hrd' : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hrd
  rw [← hrbx]
  xrun hk
  ·
    rename_i hbr
    have hne : s.regs.rcx.toBitVec ≠ s.regs.rdi.toBitVec := by simpa using hbr
    have hrcxN : s.regs.rcx.toBitVec.toNat = 8 * g.j := by rw [hrcx, BitVec.toNat_ofNat]; omega
    have hjl : g.j < 5 * a.a.p.k := by
      refine Nat.lt_of_le_of_ne hj (fun hc => hne ?_)
      apply BitVec.eq_of_toNat_eq; rw [hrcxN, hrdi]; omega
    have hjm : g.j < a.a.mw.length := by rw [hml]; exact hjl
    rw [ro_next _ _ _ hjm, region_next _ _ _ (by omega) (by omega)]
    have hA : a.a.hdr.getD 6 0#64 + BitVec.ofNat 64 (8 * g.j) = s.regs.rsi.toBitVec + s.regs.rcx.toBitVec := by
      rw [hrsi, hrcx]
    have hW : a.rt + 72#64 + BitVec.ofNat 64 (8 * g.j) = s.regs.rbp.toBitVec + s.regs.rcx.toBitVec := by
      rw [hrbp, hrcx]
    rw [hA, hW]
    have hrsiN : s.regs.rsi.toBitVec.toNat = (a.a.hdr.getD 6 0#64).toNat := by rw [hrsi]
    have hrbpN : s.regs.rbp.toBitVec.toNat = a.rt.toNat + 72 := by rw [hrbp, hrt72]
    xrun hk
    xcut (.cp ⟨g.j + 1, g.x, g.φ⟩)
    · refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hrsi, hrdi, ?_,
        hjl, hrep, hgeo, hka, hφ, hφ_pk, hrtl, hroom⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hrcxN]; simp only [BitVec.toNat_ofNat]; omega
    · rw [← hA, ← hW, hrbx] at hm
      rw [← ro_take_succ _ _ _ hjm, ← w_take_succ _ _ _ hjm]
      xsep hm
    · omega
  ·
    rename_i hbr
    have hj5 : g.j = 5 * a.a.p.k := by
      have h1 := congrArg BitVec.toNat hbr
      rw [hrcx, BitVec.toNat_ofNat, hrdi] at h1; omega
    xrun hk
    have hrlt : a.rt.toNat + 72 + 40 * a.a.p.k < 2 ^ 64 := by omega
    have htop : (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat = a.rt.toNat + 72 + 40 * a.a.p.k := by
      rw [BitVec.toNat_add (a.rt + 72#64), hrt72, BitVec.toNat_ofNat]; omega
    xcut (.mem ⟨0, a.σ, g.x, g.φ, a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k), [], []⟩)
    · refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, ?_, ?_, ?_,
        Nat.zero_le _, ConLecheX86.F2.Prove.F11.InstPis.Done.zero _ _ _ _ _ _, fun _ h => absurd h List.not_mem_nil, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), hrep, hgeo, hka,
        Store.Ext.refl _, hφ, hφ_pk, (show a.rt.toNat + 72 + 40 * a.a.p.k ≤
          (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat by omega), hroom⟩
      · show s.regs.rbp.toBitVec = a.rt + 72#64 + BitVec.ofNat 64 (40 * 0)
        rw [hrbp]; simp
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k - 0
        rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide)), hK']
        rfl
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))).toNat = a.a.p.nP
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hNP
    · rw [hj5, show a.a.mw.take (5 * a.a.p.k) = a.a.mw from List.take_of_length_le (by omega),
        show a.a.mw.drop (5 * a.a.p.k) = [] from List.drop_of_length_le (by omega), pointsToWords64RO_nil,
        show 40 * a.a.p.k - 8 * (5 * a.a.p.k) = 0 by omega, memRegion_zero, sepConj_emp, emp_sepConj, hrbx] at hm
      have hm2 := sat_ent hm (by xent) (ro_give hIh)
      have hm3 := sat_ent hm2 (by xent) (ro_give (a := a.a.hdr.getD 6 0#64) hIm)
      rw [pointsToWords64_nil, Nat.sub_self, memRegion_zero, emp_sepConj, hrbp]
      xsep hm3
    · omega

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
