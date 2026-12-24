import ConLecheX86.F2.Prove.F11.G4.AuxFire32151
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.FireEntry32127
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151 ConLecheX86.F2.Prove.F11.G4.AuxFire32151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.DsAt32293 (DsAt32)

variable (T : TierI) [XHost]

omit [XHost] in
/-- The room's top at the mapped ghost (`drop32` keeps every field but `a`; the file's six projection lemmas do not
name `rt`, which `Rec` reads). -/
@[simp] theorem drop32_rt (y : IArgs T FireArgs32) : (drop32 T y).rt = y.rt := rfl

set_option maxHeartbeats 1000000 in
/-- **The entry region** (the fourth hand). -/
theorem r_entry32 {k : Nat} (hk : XInfixAt code k) (nd dR : Nat) (hnd : 48 + dR ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (y : IArgs T FireArgs32)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts32 T nd y R ra t).Region ((auxFireIC32 T fireFR32 nd).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk, hdit, hrsit⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hrsi, hFR⟩, hrep, hφt, hslack, hnd', hroom⟩ := hargs
  obtain ⟨hkacc, hracc, ⟨hroacc, hroacc32⟩, harea⟩ := hacc
  obtain ⟨tm, hInTm, htm, hU32, -, hlive⟩ := id hFR
  obtain ⟨us, hus, husl⟩ := ConLecheX86.F2.Prove.F11.levels_of_fireFR32 hrep hFR
  replace hnd' : y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hnd'
  replace hroacc : ROAcc y.a.R := hroacc
  have htl := s.regs.rsp.toBitVec.isLt
  have hlo := y.lo.isLt
  have hs40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) harea (by lia)
  have html : tm.length = 8 := htm.len
  obtain ⟨hwf, harena, -, -, -, -, -⟩ := hrep.1
  obtain ⟨hcnt, -, hlen4, -, -⟩ := ConLecheX86.F2.Roots.ViewE.lsnode2 hwf harena hus
  have hhi : (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32)).toNat = y.a.M.lvls := htm.lvls
  have hlvl32 : y.a.M.lvls < 2 ^ 32 := by
    rw [← hhi]; exact (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32)).isLt
  have hxn : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat
      = y.a.M.lvls := by
    rw [BitVec.toNat_setWidth, hhi, Nat.mod_eq_of_lt (by lia)]
  have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat + 2 + 1
      < y.x.img.us.length := by
    simp only [Handle] at hlen4; lia
  have hrdTm : RdOK s.regs.rdi.toBitVec 64 := by
    have h := roRd hroacc hInTm
    rw [html] at h
    rw [hdi]; exact h
  have hwrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15]; exact hkacc.1.2.1
  have hrdB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hwrB
  simp only [auxFireIC32, ibC, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hsp, ← h15, ro_dup hInTm, ← hdi,
    frame5 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by lia),
    split8 (lo := y.lo) (r := s.regs.rsp.toBitVec - 40#64) (by rw [hs40]; lia),
    show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  have hlvs : lvs T (drop32 T y) = us := by
    show (y.σ.store.viewLs? y.a.M.lvls).getD [] = us
    rw [hus]; rfl
  have hnL : nL T (drop32 T y) = us.length := by
    show (lvs T (drop32 T y)).length = us.length; rw [hlvs]
  have hnL32 : nL T (drop32 T y) < 2 ^ 32 := by rw [hnL]; exact husl
  have hnP : nP T (drop32 T y) = (BitVec.setWidth 32 (tm.getD 1 0#64)).toNat := by
    show y.a.M.ds.length = _
    rw [htm.nds]; exact htm.npc.symm
  have hnP32 : nP T (drop32 T y) < 2 ^ 32 := by
    rw [hnP]; exact (BitVec.setWidth 32 (tm.getD 1 0#64)).isLt
  have hnlv : u64At y.x.img.us
      ((BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat + 2)
      = BitVec.ofNat 64 (nL T (drop32 T y)) := by
    rw [hxn, hcnt, hnL]
  have hnpv : BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))
      = BitVec.ofNat 64 (nP T (drop32 T y)) := by
    rw [show tm.getD 1 0#64 >>> 0 = tm.getD 1 0#64 by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight]; rfl, hnP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hsz : ((BitVec.ofNat 64 (nL T (drop32 T y)) + 1#64 &&& 18446744073709551614#64) +
      (BitVec.ofNat 64 (nP T (drop32 T y)) + 2#64 &&& 18446744073709551614#64)) * 4#64 + 8#64
      = BitVec.ofNat 64 (nbOf T (drop32 T y)) :=
    size_calc (nL T (drop32 T y)) (nP T (drop32 T y)) hnL32 hnP32
  rw [hnlv, hnpv, hsz]
  xcallHe ha with (⟨y.rb, y.rt, y.rl⟩ : AllocArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, memRegion_zero,
      show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14]; exact hracc
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, end_any hm' (by xent)⟩))
  case hret =>
    intro s' hres
    simp only [ibAllocC, afterCall, MachineData.noMem] at hres
    obtain ⟨hrax, hrdi⟩ := hres
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      sepConj_assoc, sepConj_pure_left_comm]
    apply wpS_pure_front
    intro ⟨hle, _⟩
    have hnbt : (BitVec.ofNat 64 (nbOf T (drop32 T y))).toNat = nbOf T (drop32 T y) := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (nb_lt (nL T (drop32 T y)) (nP T (drop32 T y)) hnL32 hnP32)]
    have hnbge : 8 ≤ nbOf T (drop32 T y) := nb_ge8 (nL T (drop32 T y)) (nP T (drop32 T y))
    have hnblt : nbOf T (drop32 T y) < 2 ^ 64 := nb_lt (nL T (drop32 T y)) (nP T (drop32 T y)) hnL32 hnP32
    rw [hnbt] at hle
    have hwrt : WrOK y.rt 8 := by
      have h := hracc.2.2.2.sub 0 8 (by exact Nat.le_trans hnbge hle)
      simpa using h
    have hrdt : RdOK y.rt 8 := RdOK.of_wr hwrt
    rw [show round8 (BitVec.ofNat 64 (nbOf T (drop32 T y))).toNat = nbOf T (drop32 T y) by
      rw [hnbt]; exact round8_nbOf (nL T (drop32 T y)) (nP T (drop32 T y))]
    rw [show memRegion y.rt (nbOf T (drop32 T y))
        = memRegion y.rt 8 ∗ memRegion (y.rt + BitVec.ofNat 64 8) (nbOf T (drop32 T y) - 8) by
      have h := memRegion_split y.rt 8 (nbOf T (drop32 T y) - 8)
        (by rw [Nat.add_sub_cancel' hnbge]; exact Nat.le_of_lt hnblt)
      rwa [Nat.add_sub_cancel' hnbge] at h]
    rw [← hrax]
    have hwrt' : WrOK s'.regs.rax.toBitVec 8 := by rw [hrax]; exact hwrt
    have hrdt' : RdOK s'.regs.rax.toBitVec 8 := RdOK.of_wr hwrt'
    xrun hk
    rw [hnlv]
    have hrcxn : (BitVec.ofNat 64 (nL T (drop32 T y))).toNat = nL T (drop32 T y) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnL32 (by decide))]
    have hlvl64 : y.a.M.lvls < 2 ^ 64 := Nat.lt_trans hlvl32 (by decide)
    have hr12v : BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))
        = BitVec.ofNat 64 y.a.M.lvls := by
      apply BitVec.eq_of_toNat_eq
      rw [hxn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlvl64]
    xcut .lev
    · refine ⟨⟨rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, ?_, ?_, hrax, ?_, ?_, ?_, ?_, ?_,
        hFR, hrep, hφt, hslack, ?_, hroom, hkacc, hracc, hroacc, ?_, hle, hroacc32⟩, ?_, ?_, ?_, ?_⟩
      · rw [← hsp]
      · rw [← hsp]; exact hal
      · exact hrsit
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hdit]; exact hdi
      · rw [← hrsit]; exact hrsi
      · rw [← hsp]; exact hnd'
      · rw [← hsp]; exact harea
      · rw [hrcxn]; exact Nat.le_refl _
      · rw [h15, hr12v, hrcxn, Nat.sub_self]
        simp only [Nat.mul_zero, Nat.add_zero]
        exact base_lvl y.B y.a.M.lvls
      · rw [hrax, hrcxn, Nat.sub_self]
      · exact ⟨tm, hInTm, htm, hU32, by simp [tmDs]⟩
    · rw [hrax, h14, h15, hdi,
        pts64_halves y.rt (BitVec.ofNat 64 (nL T (drop32 T y)) <<< 32 ||| 1#64),
        (halves_hd (nL T (drop32 T y)) hnL32).1, (halves_hd (nL T (drop32 T y)) hnL32).2] at hm
      rw [hrcxn, Nat.sub_self]
      simp only [FrameS, Cells32, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Rec, csLev, hd2, drop32_rt, List.take_zero, List.map_nil,
        List.append_nil, List.length_cons, List.length_nil, X86WP.Heap.pointsToWords32, sepConj_emp]
      rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ro_dup hInTm,
        split8 (lo := y.lo) (r := s.regs.rsp.toBitVec - 40#64) (by rw [hs40]; lia),
        show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
    · rw [hrcxn]; exact meas_lev (nL T (drop32 T y)) hnL32

end ConLecheX86.F2.Prove.F11.G4.FireEntry32127
