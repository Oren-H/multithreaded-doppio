import ConLecheX86.Hand.Flush.ZeroSideLX8
import ConLecheX86.Hand.Flush.ZeroSidePWCode
import ConLecheX86.Hand.Flush.ZeroSidePWDefs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide ConLecheX86.F2.Flush.ZeroSide.Side
open ConLecheX86.Hand.Flush.ZeroSideE7 ConLecheX86.Hand.Flush.ZeroSideE7.Side
open ConLecheX86.Hand.Flush.ZeroSideLX ConLecheX86.Hand.Flush.ZeroSideLX.Side
open ConLecheX86.Hand.Flush.ZeroSideE8 ConLecheX86.Hand.Flush.ZeroSideLX8
open ConLecheX86.Hand.Flush.ZeroSideLX8.Side
open ConLecheX86.Hand.Flush.ZeroSidePW

namespace ConLecheX86.Hand.Flush.ZeroSidePW.Side

variable [XHost]

abbrev PinCellsPW (x : ZsArgsPW) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oPwmBase) ↦₆₄ x.pwmP) ∗ ((S + oPwmCount) ↦₆₄ 0#64) ∗ (x.pwmP ↦₆₄* List.replicate x.pwmWs.length 0#64) ∗
      ((S + oLongv) ↦₆₄* List.replicate x.longWs.length 0#64)) ∗
    PinCellsLX8 x.toZsArgsLX8 S W

/-- The memory of the post. -/
abbrev OutCellsPW (x : ZsArgsPW) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oPwmBase) ↦₆₄ x.pwmP) ∗ ((S + oPwmCount) ↦₆₄ 0#64) ∗ (x.pwmP ↦₆₄* List.replicate x.pwmWs.length 0#64) ∗
      ((S + oLongv) ↦₆₄* List.replicate x.longWs.length 0#64)) ∗
    OutCellsLX8 x.toZsArgsLX8 S W

def cutsPW (x : ZsArgsPW) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Side.Cut where
  lab
    | .entry => "cap_zero_side"
    | .pins => "cap_zero_side__pins"
    | .wrap => "cap_zero_side__wrap"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
        zsCPW.args x s ∧ zsCPW.acc x s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        StackAt zsReserve s.regs.rsp.toBitVec
    | .pins => fun s => Side.PinRegs t s ∧ ZsArgsAccPW x s.regs.r14.toBitVec ∧
        RdOK (s.regs.rsp.toBitVec + 8#64) 8
    | .wrap => fun s => Side.PinRegs t s ∧ ZsArgsAccPW x s.regs.r14.toBitVec ∧
        RdOK (s.regs.rsp.toBitVec + 8#64) 8 ∧
        StackAt 0 (s.regs.rsp.toBitVec - 8#64) ∧ x.gen + 1#32 = 0#32 ∧
        x.warea.length = ConLecheX86.Prove.Walk.aWords ∧
        x.wbase.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (zsCPW.pre x t.noMem ∗ R))
    | .pins => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗
        (PinCellsPW x t.regs.r14.toBitVec (WalkOut x.toZsArgs t.regs.r14.toBitVec) ∗ R))
    | .wrap => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗
        (PinCellsPW x t.regs.r14.toBitVec (Side.WalkCarry x.toZsArgs t.regs.r14.toBitVec) ∗ R))
  meas
    | .entry => fun _ => 3
    | .wrap => fun _ => 2
    | .pins => fun _ => 1

theorem zsPW_ret {x : ZsArgsPW} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : zsCPW.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8) ∗
      (OutCellsPW x t.regs.r14.toBitVec (WalkOut x.toZsArgs t.regs.r14.toBitVec) ∗ R)) :
    zsCPW.Outcome zsReserve x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by simp only [zsReserve]; omega)
  rw [show (zsReserve : Nat) = 16 from rfl, memRegion_split_top (d := 16) (n := 8) (by omega) (by omega)]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  simp only [zsCPW, OutCellsPW, oPwmBase, oPwmCount, oLongv, zsCLX8, zsCLX, zsCE7, zsCF2, zsCJ, OutCellsLX8, OutCellsLX, OutCellsE7, OutCellsF2, SideJ.OutCellsJ, Side.OutCells, MachineData.noMem] at hm ⊢
  exact hm

theorem r_pinsPW {k : Nat} (hk : XInfixAt codePW k) (x : ZsArgsPW) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsPW x R ra t).Region (zsCPW.Outcome zsReserve x R ra t) .pins := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hal, hdf, hkept, hdx, hr8, hr9⟩, haccPW, hrS⟩ := hpre
  obtain ⟨haccLX, -, -, -, -⟩ := haccPW
  obtain ⟨⟨haccE7, -, -⟩, -, -, hw88, -⟩ := haccLX
  simp only [oArenaLimitApp] at hw88
  obtain ⟨haccF2, -, -⟩ := haccE7
  obtain ⟨haccJ, hw9, hw10, hr4, hr5, hr6, hr7, hc16, hc17⟩ := haccF2
  obtain ⟨hacc, hwt, hwl, hr1, hr2, hr3⟩ := haccJ
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14]
  simp only [ZsArgsAcc, oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask, oXmapCount,
    oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase,
    oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd] at hacc
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, haw, hag, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩ := hacc
  simp only [PinCellsPW, oPwmBase, oPwmCount, oLongv, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    SideJ.PinCellsJ, Side.PinCells, ZsArgsJ.roWordsJ, ZsArgs.roWords, oLocalBase, oLocalMask,
    oLbvBase, oArenaTop, oArenaLimit, oXrecTop, oXmapMask, oXmapCount,
    oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase,
    oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd]
  xrun hk
  xend
  refine zsPW_ret (by rw [hsp]; bv_omega) hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨hdx, hr8, hr9⟩ ?_
  show m ⊨ _
  rw [hsp, h14] at hm
  rw [show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec from by bv_omega,
    show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 from by bv_omega] at hm
  simp only [OutCellsPW, oPwmBase, oPwmCount, oLongv, OutCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, OutCellsLX, OutCellsE7, oLxBase, oLpuTbl, oLpudN, OutCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    SideJ.OutCellsJ, Side.OutCells, ZsArgsJ.roWordsJ, ZsArgs.wrWords', ZsArgs.roWords,
    oLocalBase, oLocalMask, oLbvBase, oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask,
    oXmapCount, oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase,
    oPairBase, oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_wrapPW {k : Nat} (hk : XInfixAt codePW k)
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : ZsArgsPW) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsPW x R ra t).Region (zsCPW.Outcome zsReserve x R ra t) .wrap := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hal, hdf, hkept, hdx, hr8, hr9⟩, haccPW, hrS, hstk0, hcarry, hlen, hbnd⟩ := hpre
  have haccPW0 := haccPW
  obtain ⟨haccLX, -, -, -, -⟩ := haccPW
  obtain ⟨⟨haccE7, -, -⟩, -, -, -⟩ := haccLX
  obtain ⟨haccF2, -, -⟩ := haccE7
  obtain ⟨haccJ, hw9, hw10, hr4, hr5, hr6, hr7, hc16, hc17⟩ := haccF2
  obtain ⟨hacc, hwt, hwl, hr1, hr2, hr3⟩ := haccJ
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hstkR : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by simpa using hstk0.1
  have hstkW : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by simpa using hstk0.2
  rw [← h14]
  simp only [ZsArgsAcc, oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask, oXmapCount,
    oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase,
    oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd] at hacc
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, haw, hag, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩ := hacc
  simp only [PinCellsPW, oPwmBase, oPwmCount, oLongv, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    SideJ.PinCellsJ, Side.PinCells, Side.WalkCarry, ZsArgsJ.roWordsJ, ZsArgs.roWords, oLocalBase,
    oLocalMask, oLbvBase, oArenaTop, oArenaLimit, oWalkGen, oXrecTop,
    oXmapMask, oXmapCount, oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase,
    oXrecBase, oPairBase, oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN,
    oXrecLimit, oArenaEnd]
  xrun hk
  xcallH hw with (⟨x.warea, x.wbase, 0#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.Prove.Walk.Wrap.wrapC]
    xnormt
    xent
  case hal => exact hal
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hlen, hbnd⟩
  case hacc => exact ⟨haw, hag, hc13⟩
  case hend => intro _ _ _ h; exact h.elim
  case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 8#64); exact hstk0
  case hret =>
    intro s' hres
    obtain ⟨hrax', hdi', hsi', hdx', hcx', h8', h9'⟩ := hres
    xrun hk
    xcut .pins
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hal, rfl, hkept, hdx'.trans hdx,
        h8'.trans hr8, h9'.trans hr9⟩, haccPW0, hrS⟩
    · rw [← h14]
      simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, PinCellsPW, oPwmBase, oPwmCount, oLongv, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2,
        ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase, oT1mMask, oT1mCount, oT2mCount,
        SideJ.PinCellsJ, Side.PinCells, ZsArgsJ.roWordsJ,
        ZsArgs.roWords, oLocalBase, oLocalMask, oLbvBase, oArenaTop,
        oArenaLimit, oXrecTop, oXmapMask, oXmapCount, oPairMask, oRuletMask, oLeqvMask,
        oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase, oRuletBase, oLeqvBase,
        oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd] at hm ⊢
      xnorm_at hm
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (Side.walkOut_carry hcarry))))))))))))) ?_
      simp only [oWalkGen]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_entryPW {k : Nat} (hk : XInfixAt codePW k)
    (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words"))
    (x : ZsArgsPW) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsPW x R ra t).Region (zsCPW.Outcome zsReserve x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdx, hr8, hr9, hargs, hacc, hal, hstk⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨⟨⟨⟨⟨⟨⟨hz1a, hz1b, hz1c⟩, ⟨hz2a, hz2b, hz2c⟩, ⟨hz3a, hz3b, hz3c⟩, ⟨hz4a, hz4b, hz4c⟩,
    ⟨hz5a, hz5b, hz5c⟩, ⟨hz6a, hz6b, hz6c⟩, ⟨hz7a, hz7b, hz7c⟩, ⟨hz8a, hz8b, hz8c⟩,
    hwlen, hwbnd, e1, e2, e3, e4, e5, e6, e7, e8⟩, ⟨hz9a, hz9b, hz9c⟩, ⟨hz10a, hz10b, hz10c⟩,
    e9, e10⟩, ⟨hz11a, hz11b, hz11c⟩, e11⟩, ⟨hzLa, hzLb, hzLc⟩, eL⟩, ⟨hz12a, hz12b, hz12c⟩, e12, ⟨hz13a, hz13b, hz13c⟩, e13,
    ⟨hz14a, hz14b, hz14c⟩, e14⟩, ⟨hz15a, hz15b, hz15c⟩, e15, ⟨hz16a, hz16b, hz16c⟩, e16⟩ := hargs
  have haccPW0 := hacc
  obtain ⟨⟨⟨⟨⟨⟨hacc6, hwt, hwl, hr1, hr2, hr3⟩, hw9, hw10, hr4, hr5, hr6, hr7, hc16, hc17⟩, hw11, hc18⟩,
    hwL, hrL⟩, hw12, hw13, -, hw14, hc19⟩, hw15, hrP, hcP, hw16⟩ := hacc
  simp only [oPwmBase] at hrP
  simp only [oPwmCount] at hcP
  simp only [zsCJ, ZsArgsAcc, oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask, oXmapCount,
    oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase,
    oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd] at hacc6
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, haw, hag, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩ := hacc6
  simp only [zsReserve] at hstk
  have hsR : RdOK (s.regs.rsp.toBitVec - 16#64) 8 :=
    hstk.1.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega)
  have hsW : WrOK (s.regs.rsp.toBitVec - 16#64) 8 :=
    hstk.2.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega)
  have hrS : RdOK s.regs.rsp.toBitVec 8 :=
    hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hstk16 : StackAt 0 (s.regs.rsp.toBitVec - 16#64) := ⟨by simpa using hsR, by simpa using hsW⟩
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
    exact hstk16
  rw [zsCPW_pre]
  simp only [ZsCellsPW, oPwmBase, oPwmCount, oLongv, ZsCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, ZsCellsLX, ZsCellsE7, oLxBase, oLpuTbl, oLpudN, ZsCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2, oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    ZsCellsJ, ZsCells, Area.cells, ZsArgsJ.roWordsJ, ZsArgs.wrWords, ZsArgs.roWords,
    oLocalBase, oLocalMask, oLbvBase,
    oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask, oXmapCount, oPairMask, oRuletMask,
    oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase, oRuletBase, oLeqvBase,
    oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd]
  rw [← h14]
  rw [memRegion_split_top (d := 16) (n := 8) (by omega) (by omega)]
  xrun hk
  xcallH hz with (⟨x.xmap.p, x.xmap.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz1a, hz1b, hz1c, rfl, e1⟩
  case hacc => exact ha1
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres1
  obtain ⟨-, -, -, -, hdx1, hr81, hr91, -, -⟩ := hres1
  xrun hk
  xcallH hz with (⟨x.xrec.p, x.xrec.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz2a, hz2b, hz2c, rfl, e2⟩
  case hacc => exact ha2
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres2
  obtain ⟨-, -, -, -, hdx2, hr82, hr92, -, -⟩ := hres2
  xrun hk
  xcallH hz with (⟨x.pair.p, x.pair.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz3a, hz3b, hz3c, rfl, e3⟩
  case hacc => exact ha3
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres3
  obtain ⟨-, -, -, -, hdx3, hr83, hr93, -, -⟩ := hres3
  xrun hk
  xcallH hz with (⟨x.rulet.p, x.rulet.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz4a, hz4b, hz4c, rfl, e4⟩
  case hacc => exact ha4
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres4
  obtain ⟨-, -, -, -, hdx4, hr84, hr94, -, -⟩ := hres4
  xrun hk
  xcallH hz with (⟨x.leqv.p, x.leqv.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz5a, hz5b, hz5c, rfl, e5⟩
  case hacc => exact ha5
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres5
  obtain ⟨-, -, -, -, hdx5, hr85, hr95, -, -⟩ := hres5
  xrun hk
  xcallH hz with (⟨x.inst.p, x.inst.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz6a, hz6b, hz6c, rfl, e6⟩
  case hacc => exact ha6
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres6
  obtain ⟨-, -, -, -, hdx6, hr86, hr96, -, -⟩ := hres6
  xrun hk
  xcallH hz with (⟨x.t15.p, x.t15.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz7a, hz7b, hz7c, rfl, e7⟩
  case hacc => exact hwt
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres7
  obtain ⟨-, -, -, -, hdx7, hr87, hr97, -, -⟩ := hres7
  xrun hk
  xcallH hz with (⟨x.lbv.p, x.lbv.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz8a, hz8b, hz8c, rfl, by
    first
      | exact e8.symm
      | (rw [e8]; rfl)
      | (rw [e8]; simp only [cLbvBytes])
      | (rw [e8]; decide)
      | (simp only [cLbvBytes] at e8 ⊢; exact e8.symm)
      | (simp only [cLbvBytes] at e8 ⊢; omega)
      | simp [cLbvBytes, e8]⟩
  case hacc => exact hwl
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres8
  obtain ⟨-, -, -, -, hdx8, hr88, hr98, -, -⟩ := hres8
  xrun hk
  xcallH hz with (⟨x.lxP, x.lxWs⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hzLa, hzLb, hzLc, rfl, by
    first
      | exact eL.symm
      | (rw [eL]; rfl)
      | (simp only [ZsArgsLX.lx, Area.n] at eL ⊢; omega)
      | simp [eL]⟩
  case hacc => exact hwL
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hresL
  obtain ⟨-, -, -, -, hdxL, hr8L, hr9L, -, -⟩ := hresL
  xrun hk
  xcallH hz with (⟨x.t2m.p, x.t2m.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz9a, hz9b, hz9c, rfl, e9⟩
  case hacc => exact hw9
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres9
  obtain ⟨-, -, -, -, hdx9, hr89, hr99, -, -⟩ := hres9
  xrun hk
  xcallH hz with (⟨x.t1m.p, x.t1m.ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz10a, hz10b, hz10c, rfl, e10⟩
  case hacc => exact hw10
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres10
  obtain ⟨-, -, -, -, hdx10, hr810, hr910, -, -⟩ := hres10
  xrun hk
  have hc18R : WrOK ((s.regs.r14.toBitVec + 276824064#64) + 256#64) 8 := by
    rw [show (s.regs.r14.toBitVec + 276824064#64) + 256#64 = s.regs.r14.toBitVec + oLpudN from by
      simp only [oLpudN]; bv_omega]
    exact hc18
  rw [show s.regs.r14.toBitVec + 276824320#64 = (s.regs.r14.toBitVec + 276824064#64) + 256#64 from by
    bv_omega]
  generalize hR : s.regs.r14.toBitVec + 276824064#64 = R at hc18R ⊢
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 281018368#64, x.lpuWs⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz11a, hz11b, hz11c, by first | rfl | bv_omega | simp, by
    first
      | exact e11.symm
      | (rw [e11]; rfl)
      | (simp only [ZsArgsE7.lpu, Area.n] at e11 ⊢; omega)
      | simp [e11]⟩
  case hacc => exact hw11
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres11
  obtain ⟨-, -, -, -, hdx11, hr811, hr911, -, -⟩ := hres11
  xrun hk
  have hc19R : WrOK ((s.regs.r14.toBitVec + 276824064#64) + 768#64) 8 := by
    rw [show (s.regs.r14.toBitVec + 276824064#64) + 768#64 = s.regs.r14.toBitVec + oLpud2N from by
      simp only [oLpud2N]; bv_omega]
    exact hc19
  rw [show s.regs.r14.toBitVec + 276824832#64 = (s.regs.r14.toBitVec + 276824064#64) + 768#64 from by
    bv_omega]
  generalize hR2 : s.regs.r14.toBitVec + 276824064#64 = R2 at hc19R ⊢
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 297795584#64, x.lpu2Ws⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz14a, hz14b, hz14c, by first | rfl | bv_omega | simp, by
    first
      | exact e14.symm
      | (rw [e14]; rfl)
      | (simp only [ZsArgsLX8.lpu2, Area.n] at e14 ⊢; omega)
      | simp [e14]⟩
  case hacc => exact hw14
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres14
  obtain ⟨-, -, -, -, hdx14, hr814, hr914, -, -⟩ := hres14
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 37748736#64, x.wscWs⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz12a, hz12b, hz12c, by first | rfl | bv_omega | simp, by
    first
      | exact e12.symm
      | (rw [e12]; rfl)
      | (simp only [ZsArgsLX8.wsc, Area.n] at e12 ⊢; omega)
      | simp [e12]⟩
  case hacc => exact hw12
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres12
  obtain ⟨-, -, -, -, hdx12, hr812, hr912, -, -⟩ := hres12
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 520093696#64, x.llqWs⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz13a, hz13b, hz13c, by first | rfl | bv_omega | simp, by
    first
      | exact e13.symm
      | (rw [e13]; rfl)
      | (simp only [ZsArgsLX8.llq, Area.n] at e13 ⊢; omega)
      | simp [e13]⟩
  case hacc => exact hw13
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres13
  obtain ⟨-, -, -, -, hdx13, hr813, hr913, -, -⟩ := hres13
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 2490368#64, x.longWs⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz16a, hz16b, hz16c, by first | rfl | bv_omega | simp, by
    first
      | exact e16.symm
      | (rw [e16]; rfl)
      | (simp only [ZsArgsPW.tbl3, Area.n] at e16 ⊢; omega)
      | simp [e16]⟩
  case hacc => exact hw16
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres16
  obtain ⟨-, -, -, -, hdx16, hr816, hr916, -, -⟩ := hres16
  xrun hk
  xcallH hz with (⟨x.pwmP, x.pwmWs⟩ : ZwArgs)
  case hd => omega
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz15a, hz15b, hz15c, rfl, by
    first
      | exact e15.symm
      | (rw [e15]; rfl)
      | (simp only [ZsArgsPW.pwm, Area.n] at e15 ⊢; omega)
      | simp [e15]⟩
  case hacc => exact hw15
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres15
  obtain ⟨-, -, -, -, hdx15, hr815, hr915, -, -⟩ := hres15
  xrun hk
  ·
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] at *
    xcut .wrap
    · refine ⟨⟨by rw [hsp], ⟨hbx, hbp, h12, h13, h14, h15⟩, by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, rfl, hkept,
        hdx15.trans (hdx16.trans (hdx13.trans (hdx12.trans (hdx14.trans (hdx11.trans (hdx10.trans (hdx9.trans (hdxL.trans (hdx8.trans (hdx7.trans (hdx6.trans
          (hdx5.trans (hdx4.trans (hdx3.trans (hdx2.trans (hdx1.trans hdx)))))))))))))))),
        hr815.trans (hr816.trans (hr813.trans (hr812.trans (hr814.trans (hr811.trans (hr810.trans (hr89.trans (hr8L.trans (hr88.trans (hr87.trans (hr86.trans
          (hr85.trans (hr84.trans (hr83.trans (hr82.trans (hr81.trans hr8)))))))))))))))),
        hr915.trans (hr916.trans (hr913.trans (hr912.trans (hr914.trans (hr911.trans (hr910.trans (hr99.trans (hr9L.trans (hr98.trans (hr97.trans (hr96.trans
          (hr95.trans (hr94.trans (hr93.trans (hr92.trans (hr91.trans hr9))))))))))))))))⟩,
        haccPW0, by simpa using hrS, hstk16, Side.gen_carry (by omega), hwlen, hwbnd⟩
    · rw [← h14]
      subst hR
      subst hR2
      rw [show x.gen + 1#32 = 0#32 from Side.gen_carry (by omega)] at hm
      simp only [zwC, Area.zeroed, PinCellsPW, oPwmBase, oPwmCount, oLongv, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase,
        oT2mMask, oT1mBase, oT1mMask, oT1mCount, oT2mCount,
        SideJ.PinCellsJ, Side.PinCells, Side.WalkCarry, ZsArgsJ.roWordsJ,
        ZsArgs.roWords, oLocalBase, oLocalMask, oLbvBase, oArenaTop, oArenaLimit, oWalkGen,
        oXrecTop, oXmapMask, oXmapCount, oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext,
        oXmapBase, oXrecBase, oPairBase, oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase,
        oFlushN, oXrecLimit, oArenaEnd] at hm ⊢
      xnorm_at hm
      xsep hm
  ·
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] at *
    xcut .pins
    · refine ⟨⟨by rw [hsp], ⟨hbx, hbp, h12, h13, h14, h15⟩, by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, rfl, hkept,
        hdx15.trans (hdx16.trans (hdx13.trans (hdx12.trans (hdx14.trans (hdx11.trans (hdx10.trans (hdx9.trans (hdxL.trans (hdx8.trans (hdx7.trans (hdx6.trans
          (hdx5.trans (hdx4.trans (hdx3.trans (hdx2.trans (hdx1.trans hdx)))))))))))))))),
        hr815.trans (hr816.trans (hr813.trans (hr812.trans (hr814.trans (hr811.trans (hr810.trans (hr89.trans (hr8L.trans (hr88.trans (hr87.trans (hr86.trans
          (hr85.trans (hr84.trans (hr83.trans (hr82.trans (hr81.trans hr8)))))))))))))))),
        hr915.trans (hr916.trans (hr913.trans (hr912.trans (hr914.trans (hr911.trans (hr910.trans (hr99.trans (hr9L.trans (hr98.trans (hr97.trans (hr96.trans
          (hr95.trans (hr94.trans (hr93.trans (hr92.trans (hr91.trans hr9))))))))))))))))⟩,
        haccPW0, by simpa using hrS⟩
    · rw [← h14]
      subst hR
      subst hR2
      simp only [zwC, Area.zeroed, PinCellsPW, oPwmBase, oPwmCount, oLongv, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase,
        oT2mMask, oT1mBase, oT1mMask, oT1mCount, oT2mCount,
        SideJ.PinCellsJ, Side.PinCells, ZsArgsJ.roWordsJ, ZsArgs.roWords,
        oLocalBase, oLocalMask, oLbvBase, oArenaTop, oArenaLimit, oWalkGen, oXrecTop,
        oXmapMask, oXmapCount, oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext,
        oXmapBase, oXrecBase, oPairBase, oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase,
        oFlushN, oXrecLimit, oArenaEnd] at hm ⊢
      xnorm_at hm
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (Side.walkOut_done (Side.gen_nocarry (by omega))))))))))))))) ?_
      simp only [Side.WalkDone, oWalkGen]
      xsep hm

/-! ## The composition: `cap_zero_side` meets `zsCPW` -/

theorem zsPW_meets_code {k : Nat} (hk : XInfixAt codePW k)
    (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    zsCPW.Meets zsReserve (Kraken.Labels.label! "cap_zero_side") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by simp only [zsReserve]; omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cutsPW x R ra t).runs_label
    (fun | .entry => r_entryPW hk hz x R ra t
         | .pins => r_pinsPW hk x R ra t
         | .wrap => r_wrapPW hk hw x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      hargs, hacc, hal, hstk⟩ hmem

/-! ## The axiom guard -/

end ConLecheX86.Hand.Flush.ZeroSidePW.Side
