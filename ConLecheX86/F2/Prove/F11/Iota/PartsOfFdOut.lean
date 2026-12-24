import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfFdExit
import ConLecheX86.F2.Prove.F11.Iota.PartsOfAcc
import ConLecheX86.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfFdOut
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32 IbOut StripOut LArgs bodyOr0)
open ConLecheX86.F2.Prove.F11.G0.Strip (cells32_length iblist_snoc)

namespace Fd2

open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf.Fd2

end Fd2

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **The region of the field-domain loop's head.** -/
theorem r_fd2 {k : Nat} (hk : XInfixAt PartsOfT.code k) (nd : Nat) (hnd : nd + 64 ≤ cStackSlack)
    (hallo : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hll : (liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData)
    (tys : List Handle) (inner : Handle) (j : Nat) (out : List Handle)
    (σj : RState) (xj : KImg T.V) (φj : Nat) :
    (cuts2 T nd a R ra t).Region ((iotaPartsOfC T nd).Outcome 0 a R ra t)
      (.fd tys inner j out σj xj φj) := by
  xenter hk
  obtain ⟨⟨hsp0, hdf, hkept, h14t, h15t, hal16, s0, hs0, hs014, hs015, hr12, hr13, hargs, hacc⟩, hstrip,
    hrbx, hrbp, hjle, houtl, hdone, hgrown, hroomOK, hRoomGeo, houtL⟩ := hpre
  obtain ⟨⟨hS0, hB0, ⟨hdi, hsi, hdx, hcx, hr8, hnF32, hIR, hminq, hprelive, hb8, hbw⟩, hrep, hφt, hlim, hneed,
    hroom0⟩, hrt0⟩ := id hargs
  obtain ⟨hka, hra, hxacc, harea⟩ := id hacc
  obtain ⟨hi, hq, hstripP, htyslen, hinnerl, htysl⟩ := id hstrip
  obtain ⟨hrepj, hgeoj, hextj, hφj, hextj_pk, hkaj⟩ := id hgrown
  rw [hs0] at hneed harea
  have hwf : a.σ.store.WF := hrep.1.wf
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14t, ← hs014]; exact hS0
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15t, ← hs015]; exact hB0
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    rw [hsp0]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hrP : a.a.rP < 2 ^ 64 := by rw [← hsi]; exact s0.regs.rsi.toBitVec.isLt
  have hamt : amtOf a < 2 ^ 64 := by
    simp only [amtOf]
    lia
  have hnFeq : nFOf a = a.a.rl.nfields := rfl
  have hr8' : nFOf a < 2 ^ 32 := hnF32
  have hr8top : nFOf a < 2 ^ 64 := by lia
  have hrt8 := round8_ge (4 * nFOf a)
  have htl : (cells32 tys).length = nFOf a := by rw [ConLecheX86.F2.Prove.F11.G0.Strip.cells32_length]; exact htyslen
  have hol : (cells32 out).length = j := by rw [ConLecheX86.F2.Prove.F11.G0.Strip.cells32_length]; exact houtl
  have e8 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hstk : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 80 := by rw [hsp0]; exact hstk.1
  have hsw : WrOK s.regs.rsp.toBitVec 80 := by rw [hsp0]; exact hstk.2
  have hrl64 := a.rl.isLt
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hP0N : (P0 a).toNat = a.rt.toNat + round8 (4 * nFOf a) := by
    simp only [P0, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hFD0N : (FD0 a).toNat = a.rt.toNat + round8 (4 * nFOf a) + 72 := by
    simp only [FD0, P0, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hrdP0 : RdOK (P0 a) 8 := by
    refine RdOK.within_wr hwr ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia), hP0N]
    lia
  have hrdbx : RdOK s.regs.rbx.toBitVec 8 := by rw [hrbx]; exact hrdP0
  simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomFd, RoomS, IbRoom, htyslen, houtl]
  rw [← hsp0, e8, e16, e24, e32]
  xrun hk
  ·
    have hult : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (nFOf a)) = true := by assumption
    have hjlt : j < nFOf a := by
      have h := BitVec.ult_iff_toNat_lt.mp hult
      rw [hrbp, BitVec.toNat_ofNat] at h
      lia
    have hjt : j < tys.length := by lia
    have hblen : s.regs.rbp.toBitVec.toNat < (cells32 tys).length := by rw [hrbp, htl]; lia
    have hrd4 : RdOK (a.rt + s.regs.rbp.toBitVec * 4#64) 4 := by
      refine RdOK.within_wr hwr ?_
      rw [ea_idx4 (W := a.rt) (M := a.rt.toNat) (b := a.rt) rfl hrbp (Nat.le_refl _) (by lia)]
      lia
    have hwr4 : WrOK (FD0 a + s.regs.rbp.toBitVec * 4#64) 4 := by
      refine hwr.within ?_
      rw [ea_idx4 (W := FD0 a) (M := (FD0 a).toNat) (b := a.rt) rfl hrbp (by lia) (by lia)]
      lia
    have htj32 : tys[j] < 2 ^ 32 := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.nat_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (htysl tys[j] (List.getElem_mem hjt)))
    have hcellj : (cells32 tys).getD j 0#32 = BitVec.ofNat 32 tys[j] := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.cells32_getD hjt
    have hlivej : LiveE σj.store tys[j] := (htysl tys[j] (List.getElem_mem hjt)).ext hextj
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have hb := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    xrun hk
    xcallK hll with (⟨a.S, a.B, a.fe, xj, σj, φj, false, a.lo, a.lim,
        ⟨tys[j], amtOf a, j⟩⟩ : KArgs T.V LLA) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, ?_, hrbp, hlivej⟩
      · exact ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.cell_setWidth hjt rfl htj32 hrbp
      · show (BitVec.ofNat 64 (amtOf a)).toNat = amtOf a
        rw [BitVec.toNat_ofNat]
        lia
    case hrep => exact hrepj
    case hn => exact Nat.le_trans hφj hφt
    case htop => exact Nat.le_trans hφj hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hkaj
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s'' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s'') ?_ ?_ ?_ hkept ?_))
      · exact hg'
      · first | exact h14t | (rw [F7.callEntry_r14]; exact h14t)
      · first | exact h15t | (rw [F7.callEntry_r15]; exact h15t)
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax, hlv1⟩ := hres1
      have hrax' : s1.regs.rax.toBitVec.toNat = v1 := hrax
      have hv32 : v1 < 2 ^ 32 := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.nat_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1)
      have hm1' : @liftLooseBVarsFastF2 RState T.I coreWalkFuel (amtOf a) j tys[j] σj = .ok (v1, σ1) := hm1
      have hpad : FD0 a + BitVec.ofNat 64 (4 * j) = FD0 a + s.regs.rbp.toBitVec * 4#64 := by
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp]
        lia
      have hpad1 : FD0 a + s.regs.rbp.toBitVec * 4#64 + 4#64 = FD0 a + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp]
        lia
      have hlen1 : round8 (4 * nFOf a) - 4 * j - 0 - 4 = round8 (4 * nFOf a) - 4 * (j + 1) := by lia
      have hrbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = j + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hrbp]
        lia
      simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
      rw [← hrbx, hpad]
      xrun hk
      xcut (.fd tys inner (j + 1) (out ++ [v1]) σ1 x1 φ1)
      case pre =>
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, hal16, s0, hs0, hs014, hs015, hr12, hr13, hargs, hacc⟩,
          hstrip, ?_, ?_, ?_, ?_,
          DoneFd.step T hdone hjt hm1',
          ⟨hrep1, hgeoj.trans hgeo1, ConLecheX86.Model.Store.Ext.trans hextj hext1, Nat.le_trans hφ1 hφj, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextj hext1 hextj_pk hext1_pk),
            ConLecheX86.F2.Prove.F7.KAcc.of_geom hkaj hgeo1⟩, hroomOK, hRoomGeo, ?_⟩
        · exact hsp0
        · first | rfl | exact hdf
        · first | exact hkept | assumption
        · exact h14t
        · exact h15t
        · exact hrbx
        · exact hrbp1
        · lia
        · rw [List.length_append, List.length_singleton]; lia
        ·
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (houtL h hh).ext hext1
          · have : h = v1 := by simpa using hh
            rw [this]; exact hlv1
      case mem =>
        simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomFd, RoomS, IbRoom, htyslen, iblist_snoc, List.length_append,
          List.length_singleton, houtl]
        rw [← hsp0, ← hrbx, e8, e16, e24, e32, hpad]
        rw [ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.sw32_ofNat hrax', hpad1, hlen1] at hm
        xsep hm
      case meas => lia
  ·
    have hultF : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (nFOf a)) = false := by assumption
    have hjge : nFOf a ≤ j := by
      have h : ¬ (s.regs.rbp.toBitVec.toNat < (BitVec.ofNat 64 (nFOf a)).toNat) := by
        rw [← BitVec.ult_iff_toNat_lt, hultF]
        first | exact Bool.noConfusion | simp
      rw [hrbp, BitVec.toNat_ofNat] at h
      lia
    have hjeq : j = nFOf a := Nat.le_antisymm hjle hjge
    subst hjeq
    have hinner32 : inner < 2 ^ 32 := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.nat_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hinnerl)
    have hrtFN : (rtF a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) := by
      simp only [rtF, FD0, P0, BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    have hracc' : IbRoomAcc a.S (rtF a) a.rl := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.acc_mono hra (by lia) (by lia)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have hb := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    xrun hk
    refine wpS_callKW T (F := ?FT) (by xtgt) hpt
      (⟨a.S, a.B, a.fe, xj, σj, φj, a.lo, a.lim, a.rb, rtF a, a.rl, ⟨inner⟩⟩ : IArgs T PT)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [IAt, IbRoom, sigPT, emp_sepConj, sepConj_emp]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      exact ⟨ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.sw32_id hinner32, hinnerl.ext hextj⟩
    case hrep => exact hrepj
    case htop => exact Nat.le_trans hφj hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroomOK
    case hw => trivial
    case hacc => exact hkaj
    case hracc => exact hracc'
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s'' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s'') ?_ ?_ ?_ hkept ?_))
      · exact hg'
      · first | exact h14t | (rw [F7.callEntry_r14]; exact h14t)
      · first | exact h15t | (rw [F7.callEntry_r15]; exact h15t)
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s1 tt σ2 x2 φ2 rt1 hM1 hres1 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt1 hroom2 henv2
      obtain ⟨hrax1, hrdx1, hlive1⟩ := hres1
      have hrax1' : s1.regs.rax.toBitVec.toNat = tt.1 := hrax1
      have hrdx1' : s1.regs.rdx.toBitVec.toNat = tt.2 := hrdx1
      have hwf2 : σ2.store.WF := hrep2.1.wf
      have htt2lt := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.nat_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlive1)
      have htt1lt : tt.1 < 2 ^ 64 := by rw [← hrax1']; exact s1.regs.rax.toBitVec.isLt
      have hraxE : s1.regs.rax.toBitVec = BitVec.ofNat 64 tt.1 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hrax1', Nat.mod_eq_of_lt htt1lt]
      have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφj
      have hkg2 : KGeom T.V xj x2 := ⟨hgeo2.1, hgeo2.2.1, henv2, hgeo2.2.2.1, hgeo2.2.2.2.1⟩
      have hpt1 : @piTele RState T.I coreWalkFuel inner σj = .ok (tt, σ2) := hM1
      obtain ⟨args, hhd, hAacc, hnum, hga, hmdl⟩ := spine_run T hrep2.1.wf2 hlive1
      have hargsLe : args.length ≤ tt.2 := by
        have hb := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.numArgsS_le (st := σ2.store) (tt.2 + 1) (Nat.lt_succ_self _) hnum
        simpa using hb
      have hargs32 : args.length < 2 ^ 32 := Nat.lt_of_le_of_lt hargsLe (ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.nat_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlive1))
      have hargsLive : ∀ h ∈ args, LiveE σ2.store h :=
        ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.appArgsAccS_live hwf2 (tt.2 + 1) (Nat.lt_succ_self _) (by simp) hAacc
      simp only [IAt, sigPT, IbRoom]
      try dsimp only
      refine ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.wpS_pure (φ := rt1 = rtF a) (by xent) (fun hrtEq => ?_)
      subst hrtEq
      xrun hk
      xcallK hsl with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨tt.2⟩⟩ : KArgs T.V E1)
        (frame := FS)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact ⟨ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.sw32_reg hrdx1' htt2lt, hlive1⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2' hφt
      case htop => exact Nat.le_trans hφ2' hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka2
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s'' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s'') ?_ ?_ ?_ hkept ?_))
        · exact hg'
        · first | exact h14t | (rw [F7.callEntry_r14]; exact h14t)
        · first | exact h15t | (rw [F7.callEntry_r15]; exact h15t)
        · simp only [← sepConj_assoc] at hm'
          exact any_frame hm'
      case hret =>
        intro s2 nh σ3 x3 φ3 hM2 hres2 hrep3 hgeo3 hext3 hφ3 hext3_pk
        obtain ⟨hnhE, hσ3E⟩ : ((args.length, hhd) : Nat × Handle) = nh ∧ σ2 = σ3 := by
          have h := hmdl.symm.trans hM2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨h.1, h.2⟩
        subst hnhE
        subst hσ3E
        obtain ⟨hraxS, hrdxS, hliveS⟩ := hres2
        have hraxN : s2.regs.rax.toBitVec.toNat = args.length := hraxS
        have hraxSE : s2.regs.rax.toBitVec = BitVec.ofNat 64 args.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, hraxN, Nat.mod_eq_of_lt (by lia)]
        have hφ3' : φ3 ≤ a.φ := Nat.le_trans hφ3 hφ2'
        have hstk8 : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
            memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat) :=
          memRegion_split_below (n := 8) (by lia)
        simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
        try dsimp only
        xrun hk
        rw [hstk8]
        xcallHe hallo with (⟨a.rb, rtF a, a.rl⟩ : AllocArgs) (frame := FA)
        case hd => decide
        case hmem =>
          simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IbRoom]
          try dsimp only
          rw [memRegion_zero, hS']
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal'
        case hdf => first | rfl | exact hdf
        case hargs => exact hroomOK
        case hacc =>
          simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          try dsimp only
          rw [hS']
          exact hracc'
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
        case hend =>
          intro ra' a' s'' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s'') ?_ ?_ ?_ hkept ?_))
          · exact hg'
          · first | exact h14t | (rw [F7.callEntry_r14]; exact h14t)
          · first | exact h15t | (rw [F7.callEntry_r15]; exact h15t)
          · simp only [← sepConj_assoc] at hm'
            exact any_frame hm'
        case hret =>
          intro s3 hres3
          simp only [ibAllocC, afterCall, MachineData.noMem] at hres3
          obtain ⟨hraxA, hrdiA⟩ := hres3
          simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, IbRoom]
          try dsimp only
          have hnb : (s2.regs.rax.toBitVec * 4#64).toNat = 4 * args.length := by
            rw [hraxSE]
            simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
            lia
          have hka3 : KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3
          refine ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.wpS_pure (φ := (s2.regs.rax.toBitVec * 4#64).toNat ≤ a.rl.toNat - (rtF a).toNat ∧
            s3.regs.rax.toBitVec = rtF a) (by xent) (fun hpa => ?_)
          obtain ⟨hfits, hraxT⟩ := hpa
          rw [hnb] at hfits
          have hrtIN : (rtI a args.length).toNat = (rtF a).toNat + round8 (4 * args.length) := by
            have h8 := round8_ge (4 * args.length)
            have hfit := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.round8_fit (rt := (rtF a).toNat) (rl := a.rl.toNat) (n := 4 * args.length)
              hroomOK.al_top hroomOK.al_lim (by have := hroomOK.le2; lia)
            simp only [rtI, BitVec.toNat_add, BitVec.toNat_ofNat]
            have := hroomOK.le2
            lia
          have hidxGeo : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) +
              round8 (4 * args.length)) ≤ a.rl.toNat := by
            have hfit := ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.round8_fit (rt := (rtF a).toNat) (rl := a.rl.toNat) (n := 4 * args.length)
              hroomOK.al_top hroomOK.al_lim (by have := hroomOK.le2; lia)
            lia
          have hroomI : IbRoomOK a.rb (rtI a args.length) a.rl := by
            refine ⟨?_, ?_, ?_, hroomOK.al_lim⟩
            · have := hroomOK.le1; have := round8_ge (4 * args.length); lia
            · lia
            · have : round8 (4 * args.length) % 8 = 0 := by unfold round8; lia
              have := hroomOK.al_top
              lia
          have hrtIE : rtF a + BitVec.ofNat 64 (round8 (4 * args.length)) = rtI a args.length := rfl
          rw [hnb, hrtIE]
          rw [show memRegion (rtF a) (round8 (4 * args.length)) =
                memRegion (rtF a) (4 * args.length) ∗
                  memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
                    (round8 (4 * args.length) - 4 * args.length) from
              (by first
                | exact ConLecheX86.Prove.F11.Iota.PartsOf.alloc_split (rtF a) args.length (by lia)
                | exact ConLecheX86.Prove.F11.Iota.PartsOf.alloc_split T (rtF a) args.length (by lia)),
            ConLecheX86.Prove.F11.Crest.memRegion_words32B args.length (rtF a) (by lia)]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.wpS_sepExists (SepProp.entails_refl _) (fun bw => ?_)
          have hwr16 := (po_rec_acc16 T hra hRoomGeo).2
          have hrd16 := (po_rec_acc16 T hra hRoomGeo).1
          have hwr24 := (po_rec_acc24 T hra hRoomGeo).2
          have hrd24 := (po_rec_acc24 T hra hRoomGeo).1
          rw [← hrbx] at hwr16 hrd16 hwr24 hrd24
          have hrec : memRegion (P0 a + 16#64) 56 =
              memRegion (P0 a + 16#64) 8 ∗ memRegion (P0 a + 24#64) 8 ∗ memRegion (P0 a + 32#64) 40 := by
            have k1 : memRegion (P0 a + 16#64) 56
                = memRegion (P0 a + 16#64) 8 ∗ memRegion (P0 a + 16#64 + 8#64) 48 := ConLecheX86.Prove.F11.Iota.PartsOf.sp8 (P0 a + 16#64) 48 (by decide)
            have k2 : memRegion (P0 a + 24#64) 48
                = memRegion (P0 a + 24#64) 8 ∗ memRegion (P0 a + 24#64 + 8#64) 40 := ConLecheX86.Prove.F11.Iota.PartsOf.sp8 (P0 a + 24#64) 40 (by decide)
            rw [show P0 a + 16#64 + 8#64 = P0 a + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at k1
            rw [show P0 a + 24#64 + 8#64 = P0 a + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at k2
            rw [k1, k2]
          rw [hrec, ← hrbx]
          xrun hk
          xcallHe hsf with (⟨⟨σ2.store, x3.img, tt.2⟩, rtF a, args.length, bw.1⟩ : ConLecheX86.F2.Prove.F5.Spine.FillArgs)
            (frame := FF)
          case hd => decide
          case hmem =>
            simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64]
            try dsimp only
            rw [memRegion_zero, hB']
            xent
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal'
          case hdf => first | rfl | exact hdf
          case hargs =>
            refine ⟨hrep3.1, hlive1, ?_, ?_, ?_, hnum, bw.2, ?_⟩
            · exact ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.sw32_reg hrdx1' htt2lt
            · exact hraxT
            · exact hraxN
            ·
              show (rtF a).toNat + 4 * args.length ≤ 2 ^ 64
              have h1 : (rtF a).toNat ≤ a.rl.toNat := hroomOK.le2
              have h2 : a.rl.toNat < 2 ^ 64 := hrl64
              have h3 : 4 * args.length ≤ a.rl.toNat - (rtF a).toNat := hfits
              lia
          case hacc =>
            simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            try dsimp only
            refine ⟨?_, ?_⟩
            · rw [hB']; exact hka3.1.2.1
            · refine hracc'.2.2.2.within ?_
              rw [show rtF a - rtF a = 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              simp only [BitVec.toNat_ofNat]
              lia
          case hstk =>
            show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
            exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
          case hend =>
            intro ra' a' s'' hg' hm'
            exact False.elim hg'
          case hret =>
            intro s4 _
            simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2]
            try dsimp only
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            refine ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.wpS_sepExists (SepProp.entails_refl _) (fun args' => ?_)
            refine ConLecheX86.Prove.F11.Iota.PartsOf.Fd2.wpS_pure (φ := ConLecheX86.Model.Red.appArgsAccS σ2.store tt.2 [] = some args')
              (by xent) (fun hA' => ?_)
            have hargsEq : args = args' := (Option.some.inj (hA'.symm.trans hAacc)).symm
            subst hargsEq
            have hnIdxR : s.regs.r13.toBitVec.toNat = a.a.nIdx := by
              rw [hr13]
              first
                | exact hargs.1.2.2.1.2.2.1
                | exact hargs.2.2.1.2.2.1
                | exact hargs.1.2.2.2.1
            have hnIdx64 : a.a.nIdx < 2 ^ 64 := by
              rw [← hnIdxR]; exact s.regs.r13.toBitVec.isLt
            have hr13E : s.regs.r13.toBitVec = BitVec.ofNat 64 a.a.nIdx := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat, hnIdxR, Nat.mod_eq_of_lt hnIdx64]
            have hcells : List.map (BitVec.ofNat 32) args = cells32 args := rfl
            xrun hk
            ·
              have hjbe : s.regs.r13.toBitVec.ult s2.regs.rax.toBitVec = false := by assumption
              have hle : args.length ≤ a.a.nIdx := by
                have h : ¬ (s.regs.r13.toBitVec.toNat < s2.regs.rax.toBitVec.toNat) := by
                  rw [← BitVec.ult_iff_toNat_lt, hjbe]
                  first | exact Bool.noConfusion | simp
                rw [hraxN, hnIdxR] at h
                lia
              have hmin : min args.length a.a.nIdx = args.length := Nat.min_eq_left hle
              xcut (.idx tys inner out tt args 0 [] σ2 x3 φ3)
              case pre =>
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, hal16, s0, hs0, hs014, hs015, hr12, hr13, hargs, hacc⟩,
                  hstrip, ?_, ?_, ?_, rfl, houtl,
                  doneAll_start T hstrip hdone hpt1 hga, hargsLive,
                  ⟨hrep3, (hgeoj.trans hkg2).trans hgeo3, ConLecheX86.Model.Store.Ext.trans hextj hext2, hφ3', (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hextj hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextj hext2 hextj_pk hext2_pk) hext3_pk), hka3⟩,
                  hroomI, hidxGeo, htt1lt, ?_, ?_⟩
                · exact hsp0
                · first | rfl | exact hdf | assumption
                · first | exact hkept | assumption
                · exact h14t
                · exact h15t
                · exact hrbx
                · first | rfl | decide | simp
                · exact Nat.zero_le _
                ·
                  exact fun h hh => (houtL h hh).ext hext2
                ·
                  intro h hh
                  simp at hh
              case mem =>
                rw [roomIdx_start T a tys out args houtl]
                simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomS, IbRoom, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
                  htyslen, houtl, hmin]
                rw [← hsp0, ← hrbx, e8, e16, e24, e32, hstk8]
                rw [pure_sepConj_of_true hA', pure_sepConj_of_true ⟨hfits, hraxT⟩, pure_true_sepConj,
                  hB', hS', hraxT, hraxSE, hraxE, hcells] at hm
                xsep hm
              case meas => simp only [hmin]; lia
            ·
              have hjbe : s.regs.r13.toBitVec.ult s2.regs.rax.toBitVec = true := by assumption
              have hlt : a.a.nIdx < args.length := by
                have h : s.regs.r13.toBitVec.toNat < s2.regs.rax.toBitVec.toNat := by
                  rw [← BitVec.ult_iff_toNat_lt]; exact hjbe
                rw [hraxN, hnIdxR] at h
                exact h
              have hmin : min args.length a.a.nIdx = a.a.nIdx := Nat.min_eq_right (Nat.le_of_lt hlt)
              xcut (.idx tys inner out tt args 0 [] σ2 x3 φ3)
              case pre =>
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, hal16, s0, hs0, hs014, hs015, hr12, hr13, hargs, hacc⟩,
                  hstrip, ?_, ?_, ?_, rfl, houtl,
                  doneAll_start T hstrip hdone hpt1 hga, hargsLive,
                  ⟨hrep3, (hgeoj.trans hkg2).trans hgeo3, ConLecheX86.Model.Store.Ext.trans hextj hext2, hφ3', (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hextj hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextj hext2 hextj_pk hext2_pk) hext3_pk), hka3⟩,
                  hroomI, hidxGeo, htt1lt, ?_, ?_⟩
                · exact hsp0
                · first | rfl | exact hdf | assumption
                · first | exact hkept | assumption
                · exact h14t
                · exact h15t
                · exact hrbx
                · first | rfl | decide | simp
                · exact Nat.zero_le _
                ·
                  exact fun h hh => (houtL h hh).ext hext2
                ·
                  intro h hh
                  simp at hh
              case mem =>
                rw [roomIdx_start T a tys out args houtl]
                simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomS, IbRoom, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
                  htyslen, houtl, hmin]
                rw [← hsp0, ← hrbx, e8, e16, e24, e32, hstk8]
                rw [pure_sepConj_of_true hA', pure_sepConj_of_true ⟨hfits, hraxT⟩, pure_true_sepConj,
                  hB', hS', hraxT, hr13E, hraxSE, hraxE, hcells] at hm
                xsep hm
              case meas => simp only [hmin]; lia

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
