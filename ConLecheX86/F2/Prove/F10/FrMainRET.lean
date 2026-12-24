import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.Views2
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

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.F2.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.FarMem

variable [XHost]

theorem r_entry' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {preB : List (BitVec 8)} {k : Nat}
    {HK : H.Img → H.Img → Prop}
    (hk : XInfixAt code k) (D dr dp : Nat) (hD : D + 16 < 2 ^ 64) (h48 : 48 ≤ D) (hdr : dr ≤ D) (hdp : dp ≤ D)
    (hbi : ∀ lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC T lr).Meets 48 (Kraken.Labels.label! "bi_init"))
    (hrs : (ConLecheX86.F2.Prove.F1.Gap.frResetG (frV T)).Meets dr (Kraken.Labels.label! "fr_reset_ids"))
    (hpa : (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Gap.frParseF (frV T) (F.view #[]) room)).Meets dp (Kraken.Labels.label! "fr_parse"))
    (hstream : StreamInOK room)
    (x : Args T F H) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsT room preB D x R ra t).Region ((frMainCT T F room H preB HK).Outcome (D + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  obtain ⟨hbok, hbfl, hroom, hd0, ⟨hlit, hF0⟩, hpl, hil, hoc, hneeds⟩ := hargs
  obtain ⟨hbacc, hia, hda, hfa, htr, htw, hnil, hpra, hprl, hina, hoa, hha, hpnl, hrd⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [frMainC_pre]
  simp only [body, BiCells, HCells, RoCells, Fixed, IdCells, DeclCells, OrderCells, StoreCells2, F.cells_lit, ConLecheX86.F2.Prove.F1.Gap.GapCells]
  rw [← h14, ← h15]
  rw [ConLecheX86.Prove.F10.ResetIds.grantPad _ _ (by lia), ConLecheX86.Prove.F10.FrMainC16.stk_split (s.regs.rsp.toBitVec - 16#64) h48 (by lia)]
  xrun hk
  xcallHe (hbi (F.lit x.wi)) with x.bi (frame := F1)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F10.BiInit.biInitLitC, biInitC, BiCells, HCells, RoCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec - 16#64 - 48#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact hbacc
  case hstk =>
    show StackAt 48 (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.mono (StackAt.call16 hstk (by lia)) h48 (by lia)
  case hargs => exact ⟨hbok, hlit⟩
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨⟨ha, h14', h15', hdf', hk'⟩, -⟩ := hends
    repeat (first
      | exact Runs.done (Or.inl (fm_end' ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'))
      | replace hm' := any_absorb hm')
  case hret =>
    intro s1 _
    simp only [ConLecheX86.F2.Prove.F10.BiInit.biInitLitC, biInitC]
    refine fm_openL ?_
    refine ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun rN => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun img1 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun vi1 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun hs1 => ConLecheX86.Prove.F10.FrMainC16.fm_openP (fun hφ => ?_)))))
    obtain ⟨hrun, hok1, hv1, hgeo, hva1, hhr, hnw, he2, hc3, hpd1⟩ := hφ
    have hfl1 := flagsOK_of_bi hok1 hnw (hbfl rN hrun).1 (hbfl rN hrun).2
    simp only [BiCells, HCells, RoCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hva1 ⊢
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec - 16#64 - 48#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1]
    refine ConLecheX86.Prove.F10.FrMainC16.stk_swap (G := ?G) (s.regs.rsp.toBitVec - 16#64) h48 hdr (by lia) ?hent ?_
    case hent =>
      rw [e2]
      xent
    xrun hk
    xcallHe hrs with (⟨rN.st, img1, vi1, x.ids, false⟩ : ConLecheX86.F2.Prove.F1.Gap.ResetArgsG (frV T)) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F1.Gap.frResetG, ConLecheX86.F2.Prove.F1.Gap.GCells, frV, IdCells, StoreCells2, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hacc => exact ⟨BiInit.StoreAcc2.of_geom' hbacc.1 hgeo, hva1, hia⟩
    case hstk =>
      show StackAt dr (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [e1]
      exact StackAt.mono (StackAt.call16 hstk (by lia)) hdr (by lia)
    case hargs => exact ⟨hok1, ⟨hv1, hfl1, he2, hc3, declNone_of_bi hbok hrun, hpd1⟩, hroom⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, h14', h15', hdf', hk'⟩ := hends
      repeat (first
        | exact Runs.done (Or.inl (fm_end' ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'))
        | replace hm' := any_absorb hm')
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.F1.Gap.frResetG]
      refine ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun p => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun img2 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun vi2 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun ids2 =>
        ConLecheX86.Prove.F10.FrMainC16.fm_openP (fun hφ => ?_)))))
      obtain ⟨hst0, himg2, hv2, hgr2, hsa2, hva2, hia2, hidk2, -⟩ := hφ
      have hdecl0 := startM_decls hst0
      simp only [frV, ConLecheX86.F2.Prove.F1.Gap.GCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hsa2 hva2 hv2 ⊢
      refine ConLecheX86.Prove.F10.FrMainC16.stk_swap (G := ?G2) (s.regs.rsp.toBitVec - 16#64) hdr hdp (by lia) ?hent2 ?_
      case hent2 =>
        try rw [e1]
        xent
      xrun hk
      xcallHe hpa with (⟨⟨p, ⟨img2, vi2, ids2, x.wi⟩, ConLecheX86.Prove.F10.FrMainC16.preA, preB, x.tb, x.pb, x.hpb⟩, .start, x.sm⟩ : ConLecheX86.F2.Prove.F1.Gap.FrArgsF (frV T) (F.view #[])) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F1.PsLines2.withRd, ConLecheX86.F2.Prove.F1.Gap.frParseF, ConLecheX86.F2.Prove.F1.Gap.PCellsS, PCells, frV, RestFam.view, IdCells, StoreCells2, DeclCells, F.cells_lit, callEntry, afterCall,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        try rw [e1]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨rfl, rfl, hpl, himg2, hv2, ⟨?_, .start himg2.st.wf2 hd0.size⟩, hF0 _ _ hrun hst0⟩
        · show DeclsOK (#[] ++ p.decls) (F.d x.wi)
          rw [hdecl0]; exact hd0
      case hacc =>
        have hS := hda.1
        refine ⟨⟨hpra, ?_, ?_, htr, htw, hnil, ⟨hsa2, hva2, hia2, hda, hfa⟩, hrd.2⟩, hrd.1⟩
        · show RdOK (s.regs.r14.toBitVec + 744#64) 8
          xacc
        · show RdOK (s.regs.r14.toBitVec + 2168#64) 8
          xacc
      case hstk =>
        show StackAt dp (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [e1]
        exact StackAt.mono (StackAt.call16 hstk (by lia)) hdp (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha, h14', h15', hdf', hk'⟩ := hends
        repeat (first
          | exact Runs.done (Or.inl (fm_end' ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'))
          | replace hm' := any_absorb hm')
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.F1.PsLines2.withRd, ConLecheX86.F2.Prove.F1.Gap.frParseF]
        refine ConLecheX86.F2.Prove.F10.FrMainC16.fm_openL ?_
        refine ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun p1 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun m1 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun q1 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun b1 =>
          ConLecheX86.Prove.F10.FrMainC16.fm_openP (fun hφ => ?_)))))
        obtain ⟨hst1, hpok1, hpacc1, hgr1, hkp1, hidk1⟩ := hφ
        simp only [ConLecheX86.F2.Prove.F1.Gap.PCellsS, PCells, frV, RestFam.view, IdCells, StoreCells2, DeclCells, callEntry, afterCall,
          MachineData.noMem, Reg64s.get64, Reg64s.set64] at hpacc1 ⊢
        have hS := hda.1
        have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
        have hwf0 := hok1.wf2
        obtain ⟨-, -, hdec1, hnm1⟩ := hstream rN.st p p1 preB hwf0 hpl hst0 ⟨m1, hst1⟩
        have hdk1 : DeclsOK (#[] ++ p1.decls) (F.d q1.wi) := hpok1.2.2.1.1
        xrun hk
        ·
          rename_i h5 _
          have hn5 : (F.d q1.wi).n = 5 := by
            have hc := hdk1.cap58; have hn := hdk1.nle
            have := congrArg BitVec.toNat h5
            simp only [BitVec.toNat_ofNat] at this
            omega
          have hsz5 : p1.decls.size = 5 := by
            have := hdk1.size; rw [Array.size_append] at this; simp at this; lia
          xcut (.key ⟨rN, p, p1, q1.img, q1.vi, q1.ids, q1.wi, hs1, b1⟩)
          · refine ⟨⟨?_, ?_, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, ?_, ?_,
              ⟨hbok, hbfl, hroom, hd0, ⟨hlit, hF0⟩, hpl, hil, hoc, hneeds⟩,
              ⟨hbacc, hia, hda, hfa, htr, htw, hnil, hpra, hprl, hina, hoa, hha, hpnl, hrd⟩, hD⟩,
              ⟨hrun, hst0, ⟨m1, hst1⟩, hpok1, hpacc1, hhr, hn5, hsz5, hdec1, hnm1, hkp1,
                hgeo.trans ((ConLecheX86.F2.Prove.F10.BiInit.Geom.of_grow hgr2).trans (ConLecheX86.F2.Prove.F10.BiInit.Geom.of_grow hgr1)),
                ConLecheX86.Prove.Twin.IdKeepW.trans' hidk2.wide hidk1⟩, ?_, ?_, ?_, ?_⟩
            · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64
              rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
              ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · show StackAt D (s.regs.rsp.toBitVec - 8#64 - 8#64)
              rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              exact StackAt.call16 hstk (by lia)
            · show RdOK (s.regs.rsp.toBitVec - 8#64 + 8#64) 8
              rw [show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              exact hrR
            · rfl
            · trivial
            · first | trivial | (intro j hj; exact absurd hj (by simp))
            · first | trivial | (intro j _ hj; exact absurd hj (by simp))
          · simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells, ConLecheX86.F2.Prove.F1.Gap.GapCells]
            rw [show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              ConLecheX86.Prove.F10.FrMainC16.stk_split (s.regs.rsp.toBitVec - 16#64) hdp (by lia)]
            xsep hm
        ·
          intro m hm
          have hm' := any_frame hm
          repeat (first
            | exact Runs.done (Or.inl (fm_end' ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm'))
            | replace hm' := any_absorb hm')

end ConLecheX86.F2.Prove.F10.FrMainC16.Twin
