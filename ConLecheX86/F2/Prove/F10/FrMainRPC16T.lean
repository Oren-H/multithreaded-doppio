import ConLecheX86.Prove.F10.PrepCuts
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)
open ConLecheX86.Prove.Pins.Init (initC)

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

variable [XHost]

theorem r_parsed' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {preB : List (BitVec 8)} {k : Nat}
    {K : H.Img → H.Img → Prop}
    (hk : XInfixAt code k) (D dq : Nat) (hdq : dq ≤ D)
    (hpp : (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK H K).Meets dq (Kraken.Labels.label! "pr_prepare"))
    (hpn : initC.Meets 0 (Kraken.Labels.label! "pn_init"))
    (x : Args T F H) (R : SepProp) (ra : Int64) (t : MachineData) (g : G3 T F) :
    (cutsT room preB D x R ra t).Region ((frMainCT T F room H preB K).Outcome (D + 16) x R ra t) (.parsed g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hsaved, hdf, hkept, hstk, hret8, hargs, hacc, hD⟩, hM⟩ := hpre
  obtain ⟨hrun, hs0, hst0, hs2, hst2, ⟨hio, ⟨hvo, hflo, he2o, hc3o, hdzo⟩, ⟨hdo, hfo⟩⟩, ⟨hsa, hva, hia, ⟨hda, hfa⟩⟩, hhr, h6, hkeys,
    hkf, hkp, hdec, hgeo, hidk⟩ := hM
  obtain ⟨hbiok, hbfl, hidr, hd0, hF0, hpl, hil, h28, hneeds⟩ := hargs
  obtain ⟨hba, hia0, hda0, hfa0, htr, htw, hnr, hpr, hplr, hinr, hoa, hha, hpnl, htab⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, Fixed]
  rw [memRegion_split_top (r := s.regs.rsp.toBitVec - 8#64) (n := dq) hdq (by lia)]
  xrun hk
  xcallHe hpp with (⟨g.p3.st, g.img, g.p1.decls, g.p3.decls, g.keys, F.d g.wi, x.o, x.hi⟩ :
    F2.Prove.F10.Prep.Args H) (frame := F1)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK, prPrepC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    have hcap : (F.d g.wi).cap = (F.d x.wi).cap := h28.2.2 _ hkp
    have hbcap : (F.d g.wi).bcap = (F.d x.wi).bcap := hneeds.1 _ hkp
    exact ⟨hio.st, hdo.1, h6, hkeys, hkf, ⟨hcap ▸ h28.1, hcap ▸ h28.2.1⟩,
      hneeds.2 _ _ _ _ ⟨hio.st, hdo.1, hflo, hdec⟩ hcap hbcap⟩
  case hacc => exact ⟨hsa, hda, hoa, hha⟩
  case hstk => exact StackAt.mono hstk hdq (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, by give_mem hm'⟩))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK, prPrepC]
    refine wpS_open2 (fun ord hi' hφ => ?_)
    obtain ⟨hprep, hob, hacc', hkeep⟩ := hφ
    have hS := hsa.1
    xrun hk
    xcallHe hpn with (⟨x.pa, x.pl, x.c0, x.d0,
        (BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen).toNat⟩ : ConLecheX86.Prove.Pins.Init.Args) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [initC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs => rfl
    case hacc => exact ⟨by xacc, by xacc⟩
    case hstk => exact StackAt.mono hstk (Nat.zero_le _) (by lia)
    case hend =>
      intro ra' a' s'' hends _
      exact hends.elim
    case hret =>
      intro s'' _
      simp only [initC]
      xrun hk
      refine exit_end (fun m hm => ?_)
      have epl : BitVec.ofNat 64 (BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen).toNat =
          BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen := by
        rw [BitVec.toNat_ofNat]
        exact congrArg _ (Nat.mod_eq_of_lt ConLecheX86.Hand.Own.PinConst.pnLen_lt)
      rw [epl] at hm
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · apply sysv_ret_mem (by lia)
        simp only [frMainCT, frMainC, MachineData.noMem]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (Entails.sepExists_right (⟨g.rN, g.p0, g.p1, g.p2, g.p3, g.img, g.vi, g.ids, g.wi, g.hs, ord, hi', g.gp⟩ :
            Out T F H) (SepProp.pure_intro ?_))))) ?_
        · rw [← h14, ← h15]
          exact ⟨hrun, hs0, hst0, hs2, hst2, hprep, hob, hio, ⟨hvo, hflo, he2o, hc3o, hdzo⟩, ⟨hdo, hfo⟩, hsa, hva, hia, ⟨hda, hfa⟩, hhr,
            hacc', hkp, hdec, hgeo, hidk, hkeep⟩
        · rw [hsp, ConLecheX86.Prove.F10.ResetIds.grantPad _ _ hD, ← h14, ← h15]
          have e1 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e2 : s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e1, e2, memRegion_split_top (r := s.regs.rsp.toBitVec - 8#64) (n := dq) hdq (by lia)]
          refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
          dsimp only [BiCells, HCells, RoCells, Fixed]
          xsep hm

end ConLecheX86.F2.Prove.F10.FrMainC16.Twin
