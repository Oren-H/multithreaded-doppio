import ConLecheX86.Hand.Flush.ZeroSideLX8
import ConLecheX86.Hand.Flush.ZeroSidePWCode
import ConLecheX86.Hand.Flush.ZeroSidePWDefs
import ConLecheX86.F2.Prove.Kept.ZeroRules
import ConLecheX86.Hand.Prove.F0.X2Layout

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
      ((S + oLongv) ↦₆₄* List.replicate x.longWs.length 0#64) ∗ ((S + oFmask) ↦₆₄* List.replicate x.maskWs.length 0#64) ∗
      ((S + oCtxTop) ↦₆₄ x.ctxTop) ∗ ((S + oAskBase) ↦₆₄ x.askP) ∗ (x.askP ↦₆₄* List.replicate x.askWs.length 0#64) ∗
      ((S + oRk) ↦₆₄* List.replicate x.rkWs.length 0#64) ∗ ((S + oNq) ↦₆₄ 0#64) ∗ ((S + oNqA) ↦₆₄ 0#64)) ∗
    PinCellsLX8 x.toZsArgsLX8 S W

abbrev XIn (S r b : BitVec 64) (sp : List (BitVec 64)) : SepProp :=
  memRegion (r - 48#64) 32 ∗ (((S + 56098816#64) ↦₆₄* sp) ∗ ConLecheX86.F2.Prove.Kept.SecondX.X2Any S b)

abbrev XOut (S r b : BitVec 64) : SepProp :=
  memRegion (r - 48#64) 32 ∗ (((S + 56098816#64) ↦₆₄* List.replicate ConLecheX86.F2.Prove.Kept.SecondX.spareLen 0#64) ∗ ConLecheX86.F2.Prove.Kept.SecondX.X2Held S b ∅)

/-- The memory of the post: the same with the open context's count 0. -/
abbrev OutCellsPW (x : ZsArgsPW) (S : BitVec 64) (W : SepProp) : SepProp :=
  (((S + oPwmBase) ↦₆₄ x.pwmP) ∗ ((S + oPwmCount) ↦₆₄ 0#64) ∗ (x.pwmP ↦₆₄* List.replicate x.pwmWs.length 0#64) ∗
      ((S + oLongv) ↦₆₄* List.replicate x.longWs.length 0#64) ∗ ((S + oFmask) ↦₆₄* List.replicate x.maskWs.length 0#64) ∗
      ((S + oCtxTop) ↦₆₄ 0#64) ∗ ((S + oAskBase) ↦₆₄ x.askP) ∗ (x.askP ↦₆₄* List.replicate x.askWs.length 0#64) ∗
      ((S + oRk) ↦₆₄* List.replicate x.rkWs.length 0#64) ∗ ((S + oNq) ↦₆₄ 0#64) ∗ ((S + oNqA) ↦₆₄ 0#64)) ∗
    OutCellsLX8 x.toZsArgsLX8 S W

def cutsPW (x : ZsArgsPW) (R0 R : SepProp) (ra : Int64) (t : MachineData) : Cuts Side.Cut where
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
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (zsCPW.pre x t.noMem ∗ R0))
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
  apply sysv_ret_mem (by simp only [zsReserve]; lia)
  rw [show (zsReserve : Nat) = 16 from rfl, memRegion_split_top (d := 16) (n := 8) (by lia) (by lia)]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  simp only [zsCPW, OutCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, zsCLX8, zsCLX, zsCE7, zsCF2, zsCJ, OutCellsLX8, OutCellsLX, OutCellsE7, OutCellsF2, SideJ.OutCellsJ, Side.OutCells, MachineData.noMem] at hm ⊢
  exact hm

theorem r_pinsPW {k : Nat} (hk : XInfixAt codePW k) (x : ZsArgsPW) (R0 R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsPW x R0 R ra t).Region (zsCPW.Outcome zsReserve x R ra t) .pins := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hal, hdf, hkept, hdx, hr8, hr9⟩, haccPW, hrS⟩ := hpre
  obtain ⟨haccLX, -, -, -, -, -, hcT, -, -, -⟩ := haccPW
  simp only [oCtxTop] at hcT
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
  simp only [PinCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    SideJ.PinCellsJ, Side.PinCells, ZsArgsJ.roWordsJ, ZsArgs.roWords, oLocalBase, oLocalMask,
    oLbvBase, oArenaTop, oArenaLimit, oXrecTop, oXmapMask, oXmapCount,
    oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase,
    oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd]
  xrun hk
  xend
  refine zsPW_ret (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨hdx, hr8, hr9⟩ ?_
  show m ⊨ _
  rw [hsp, h14] at hm
  rw [show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
  simp only [OutCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, OutCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, OutCellsLX, OutCellsE7, oLxBase, oLpuTbl, oLpudN, OutCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    SideJ.OutCellsJ, Side.OutCells, ZsArgsJ.roWordsJ, ZsArgs.wrWords', ZsArgs.roWords,
    oLocalBase, oLocalMask, oLbvBase, oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask,
    oXmapCount, oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase,
    oPairBase, oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_wrapPW {k : Nat} (hk : XInfixAt codePW k)
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : ZsArgsPW) (R0 R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsPW x R0 R ra t).Region (zsCPW.Outcome zsReserve x R ra t) .wrap := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hal, hdf, hkept, hdx, hr8, hr9⟩, haccPW, hrS, hstk0, hcarry, hlen, hbnd⟩ := hpre
  have haccPW0 := haccPW
  obtain ⟨haccLX, -, -, -, -, -, -, -, -, -⟩ := haccPW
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
  simp only [PinCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    SideJ.PinCellsJ, Side.PinCells, Side.WalkCarry, ZsArgsJ.roWordsJ, ZsArgs.roWords, oLocalBase,
    oLocalMask, oLbvBase, oArenaTop, oArenaLimit, oWalkGen, oXrecTop,
    oXmapMask, oXmapCount, oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase,
    oXrecBase, oPairBase, oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN,
    oXrecLimit, oArenaEnd]
  xrun hk
  xcallH hw with (⟨x.warea, x.wbase, 0#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs)
  case hd => lia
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
      simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, PinCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2,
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

/-! ## The places of the blocks -/

/-- A block behind the prefix `A`, and where it ends. -/
theorem blk_next {A b : Program} {k j : Nat} (h : XInfixAt (A ++ b) k) (he : k + A.length = j) :
    XInfixAt b j ∧ k + (A ++ b).length = j + b.length := ⟨infix_right_at h he, len_app_at he rfl⟩

/-- The blocks of the entry region that begin with a read or a write of the state block, each at its place. -/
theorem codePW_blocks {k : Nat} (hk : XInfixAt codePW k) :
    XInfixAt bLX (k + b0LXa.length) ∧ XInfixAt b0LXb (k + b0LXa.length + bLX.length) ∧
    XInfixAt bE7N (k + b0LXa.length + bLX.length + b0LXb.length) ∧
    XInfixAt bE7b (k + b0LXa.length + bLX.length + b0LXb.length + bE7N.length) ∧
    XInfixAt bPW (k + b0LXa.length + bLX.length + b0LXb.length + bE7N.length + bE7b.length + ConLecheX86.Hand.Flush.ZeroSideE8.Side.bE8.length + bLV.length + bFM.length) ∧
    XInfixAt bAsk (k + b0LXa.length + bLX.length + b0LXb.length + bE7N.length + bE7b.length + ConLecheX86.Hand.Flush.ZeroSideE8.Side.bE8.length + bLV.length + bFM.length +
      bPW.length) ∧
    XInfixAt b1PW (k + b0LXa.length + bLX.length + b0LXb.length + bE7N.length + bE7b.length + ConLecheX86.Hand.Flush.ZeroSideE8.Side.bE8.length + bLV.length + bFM.length +
      bPW.length + bAsk.length) := by
  have h11 := infix_append_left (infix_append_left (show XInfixAt (_ ++ b2N ++ Side.b3) k from hk))
  have h10 := infix_append_left h11
  have h9 := infix_append_left h10
  have h8 := infix_append_left h9
  have h7 := infix_append_left h8
  have h6 := infix_append_left h7
  have h5 := infix_append_left h6
  have h4 := infix_append_left h5
  have h3 := infix_append_left h4
  have h2 := infix_append_left h3
  have p2 := blk_next h2 rfl
  have p3 := blk_next h3 p2.2
  have p4 := blk_next h4 p3.2
  have p5 := blk_next h5 p4.2
  have p6 := blk_next h6 p5.2
  have p7 := blk_next h7 p6.2
  have p8 := blk_next h8 p7.2
  have p9 := blk_next h9 p8.2
  have p10 := blk_next h10 p9.2
  have p11 := blk_next h11 p10.2
  exact ⟨p2.1, p3.1, p4.1, p5.1, p9.1, p10.1, p11.1⟩

omit [XHost] in
/-- Two offsets from one address add up. -/
theorem addr_add (S : BitVec 64) {a b c : Nat} (h : a + b = c) :
    S + BitVec.ofNat 64 a + BitVec.ofNat 64 b = S + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

set_option maxHeartbeats 4000000 in
theorem r_entryPW {k : Nat} (hk : XInfixAt codePW k)
    (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (hzr : ConLecheX86.F2.Prove.Kept.SecondX.zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules"))
    (x : ZsArgsPW) (b : BitVec 64) (sp : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData)
    (hspl : sp.length = ConLecheX86.F2.Prove.Kept.SecondX.spareLen) (hspw : (t.regs.r14.toBitVec + 56098816#64).toNat + 524288 ≤ 2 ^ 64)
    (hwSp : WrOK (t.regs.r14.toBitVec + 56098816#64) 524288) (hwS : WrOK t.regs.r14.toBitVec 4096) (hw2 : WrOK b ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES)
    (hst48 : StackAt 48 t.regs.rsp.toBitVec) :
    (cutsPW x (XIn t.regs.r14.toBitVec t.regs.rsp.toBitVec b sp ∗ R) (XOut t.regs.r14.toBitVec t.regs.rsp.toBitVec b ∗ R) ra t).Region
      (zsCPW.Outcome zsReserve x (XOut t.regs.r14.toBitVec t.regs.rsp.toBitVec b ∗ R) ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdx, hr8, hr9, hargs, hacc, hal, hstk⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14] at hspw hwSp hwS
  rw [← hsp] at hst48
  have hstkR : StackAt 32 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hst48.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), hst48.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨hz1a, hz1b, hz1c⟩, ⟨hz2a, hz2b, hz2c⟩, ⟨hz3a, hz3b, hz3c⟩, ⟨hz4a, hz4b, hz4c⟩,
    ⟨hz5a, hz5b, hz5c⟩, ⟨hz6a, hz6b, hz6c⟩, ⟨hz7a, hz7b, hz7c⟩, ⟨hz8a, hz8b, hz8c⟩,
    hwlen, hwbnd, e1, e2, e3, e4, e5, e6, e7, e8⟩, ⟨hz9a, hz9b, hz9c⟩, ⟨hz10a, hz10b, hz10c⟩,
    e9, e10⟩, ⟨hz11a, hz11b, hz11c⟩, e11⟩, ⟨hzLa, hzLb, hzLc⟩, eL⟩, ⟨hz12a, hz12b, hz12c⟩, e12, ⟨hz13a, hz13b, hz13c⟩, e13,
    ⟨hz14a, hz14b, hz14c⟩, e14⟩, ⟨hz15a, hz15b, hz15c⟩, e15, ⟨⟨hz16a, hz16b, hz16c⟩, e16⟩, ⟨hz17a, hz17b, hz17c⟩, e17, ⟨hz18a, hz18b, hz18c⟩, e18, ⟨hz19a, hz19b, hz19c⟩, e19⟩ := hargs
  have haccPW0 := hacc
  obtain ⟨⟨⟨⟨⟨⟨hacc6, hwt, hwl, hr1, hr2, hr3⟩, hw9, hw10, hr4, hr5, hr6, hr7, hc16, hc17⟩, hw11, hc18⟩,
    hwL, hrL⟩, hw12, hw13, -, hw14, hc19⟩, hw15, hrP, hcP, hw16, hw17, -, hw18, hrA, hw19, hcQ, hcA⟩ := hacc
  simp only [oPwmBase] at hrP
  simp only [oPwmCount] at hcP
  simp only [oAskBase] at hrA
  simp only [oNq] at hcQ
  simp only [oNqA] at hcA
  simp only [zsCJ, ZsArgsAcc, oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask, oXmapCount,
    oPairMask, oRuletMask, oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase,
    oRuletBase, oLeqvBase, oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd] at hacc6
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, haw, hag, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩ := hacc6
  simp only [zsReserve] at hstk
  have hsR : RdOK (s.regs.rsp.toBitVec - 16#64) 8 :=
    hstk.1.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; lia)
  have hsW : WrOK (s.regs.rsp.toBitVec - 16#64) 8 :=
    hstk.2.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; lia)
  have hrS : RdOK s.regs.rsp.toBitVec 8 :=
    hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hstk16 : StackAt 0 (s.regs.rsp.toBitVec - 16#64) := ⟨by simpa using hsR, by simpa using hsW⟩
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hstk16
  rw [zsCPW_pre]
  simp only [ZsCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, ZsCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, ZsCellsLX, ZsCellsE7, oLxBase, oLpuTbl, oLpudN, ZsCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2, oT2mBase, oT2mMask, oT1mBase,
    oT1mMask, oT1mCount, oT2mCount,
    ZsCellsJ, ZsCells, Area.cells, ZsArgsJ.roWordsJ, ZsArgs.wrWords, ZsArgs.roWords,
    oLocalBase, oLocalMask, oLbvBase,
    oArenaTop, oArenaLimit, oWalkGen, oXrecTop, oXmapMask, oXmapCount, oPairMask, oRuletMask,
    oLeqvMask, oInstMask, oPnN, oPnNext, oXmapBase, oXrecBase, oPairBase, oRuletBase, oLeqvBase,
    oInstBase, oWalkBase, oScrBase, oFlushN, oXrecLimit, oArenaEnd]
  rw [← h14]
  rw [memRegion_split_top (d := 16) (n := 8) (by lia) (by lia)]
  rw [← hsp]
  simp only [XIn, XOut]
  have hB := codePW_blocks hk
  xstep 2
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 880#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 880#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 560#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 560#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.xmap.p, x.xmap.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz1a, hz1b, hz1c, rfl, e1⟩
  case hacc => exact ha1
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres1
  obtain ⟨-, -, -, -, hdx1, hr81, hr91, -, -⟩ := hres1
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 888#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 888#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 2152#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 2152#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.xrec.p, x.xrec.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz2a, hz2b, hz2c, rfl, e2⟩
  case hacc => exact ha2
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres2
  obtain ⟨-, -, -, -, hdx2, hr82, hr92, -, -⟩ := hres2
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 896#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 896#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 592#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 592#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.pair.p, x.pair.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz3a, hz3b, hz3c, rfl, e3⟩
  case hacc => exact ha3
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres3
  obtain ⟨-, -, -, -, hdx3, hr83, hr93, -, -⟩ := hres3
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 904#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 904#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 608#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 608#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hzr with (⟨⟨x.rulet.p, x.rulet.ws⟩, sp, b⟩ : ConLecheX86.F2.Prove.Kept.SecondX.ZrArgs)
  case hd => lia
  case hmem => simp only [ConLecheX86.F2.Prove.Kept.SecondX.zrC, zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨⟨hz4b, hz4c, rfl, e4⟩, hspl, hspw⟩
  case hacc => exact ⟨ha4, hwSp, hwS, hw2⟩
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstkR
  case hret =>
  intro _ hres4
  obtain ⟨hdx4, hr84, hr94, -, -⟩ := hres4
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 912#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 912#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 624#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 624#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.leqv.p, x.leqv.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz5a, hz5b, hz5c, rfl, e5⟩
  case hacc => exact ha5
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres5
  obtain ⟨-, -, -, -, hdx5, hr85, hr95, -, -⟩ := hres5
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 920#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 920#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 640#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 640#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.inst.p, x.inst.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz6a, hz6b, hz6c, rfl, e6⟩
  case hacc => exact ha6
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres6
  obtain ⟨-, -, -, -, hdx6, hr86, hr96, -, -⟩ := hres6
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1480#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1480#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 656#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 656#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.t15.p, x.t15.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz7a, hz7b, hz7c, rfl, e7⟩
  case hacc => exact hwt
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres7
  obtain ⟨-, -, -, -, hdx7, hr87, hr97, -, -⟩ := hres7
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1488#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1488#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.lbv.p, x.lbv.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz8a, hz8b, hz8c, rfl, by
    first
      | exact e8.symm
      | (rw [e8]; rfl)
      | (rw [e8]; simp only [cLbvBytes])
      | (rw [e8]; decide)
      | (simp only [cLbvBytes] at e8 ⊢; exact e8.symm)
      | (simp only [cLbvBytes] at e8 ⊢; lia)
      | simp [cLbvBytes, e8]⟩
  case hacc => exact hwl
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres8
  obtain ⟨-, -, -, -, hdx8, hr88, hr98, -, -⟩ := hres8
  refine nil_goto_at hB.1 rfl ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 3632#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 3632#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.lxP, x.lxWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hzLa, hzLb, hzLc, rfl, by
    first
      | exact eL.symm
      | (rw [eL]; rfl)
      | (simp only [ZsArgsLX.lx, Area.n] at eL ⊢; lia)
      | simp [eL]⟩
  case hacc => exact hwL
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hresL
  obtain ⟨-, -, -, -, hdxL, hr8L, hr9L, -, -⟩ := hresL
  refine nil_goto_at hB.2.1 rfl ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1496#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1496#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1504#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1504#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.t2m.p, x.t2m.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz9a, hz9b, hz9c, rfl, e9⟩
  case hacc => exact hw9
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres9
  obtain ⟨-, -, -, -, hdx9, hr89, hr99, -, -⟩ := hres9
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1536#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1536#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1544#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1544#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.t1m.p, x.t1m.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz10a, hz10b, hz10c, rfl, e10⟩
  case hacc => exact hw10
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres10
  obtain ⟨-, -, -, -, hdx10, hr810, hr910, -, -⟩ := hres10
  refine nil_goto_at hB.2.2.1 rfl ?_
  xnorm
  xstep 1
  have hc18R : WrOK ((s.regs.r14.toBitVec + 276824064#64) + 256#64) 8 := by
    rw [show (s.regs.r14.toBitVec + 276824064#64) + 256#64 = s.regs.r14.toBitVec + oLpudN from addr_add _ (by lia)]
    exact hc18
  rw [show s.regs.r14.toBitVec + 276824320#64 = (s.regs.r14.toBitVec + 276824064#64) + 256#64 from (addr_add _ (by lia)).symm]
  generalize hR : s.regs.r14.toBitVec + 276824064#64 = R at hc18R ⊢
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := R + 256#64) (by xent))
    (show WrOK (R + 256#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 58265664#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 58265664#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 58265672#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 58265672#64) 8 from by with_reducible assumption)) ?_
  xnorm
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 281018368#64, x.lpuWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz11a, hz11b, hz11c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e11.symm
      | (rw [e11]; rfl)
      | (simp only [ZsArgsE7.lpu, Area.n] at e11 ⊢; lia)
      | simp [e11]⟩
  case hacc => exact hw11
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres11
  obtain ⟨-, -, -, -, hdx11, hr811, hr911, -, -⟩ := hres11
  refine nil_goto_at hB.2.2.2.1 rfl ?_
  xnorm
  xstep 1
  have hc19R : WrOK ((s.regs.r14.toBitVec + 276824064#64) + 768#64) 8 := by
    rw [show (s.regs.r14.toBitVec + 276824064#64) + 768#64 = s.regs.r14.toBitVec + oLpud2N from addr_add _ (by lia)]
    exact hc19
  rw [show s.regs.r14.toBitVec + 276824832#64 = (s.regs.r14.toBitVec + 276824064#64) + 768#64 from (addr_add _ (by lia)).symm]
  generalize hR2 : s.regs.r14.toBitVec + 276824064#64 = R2 at hc19R ⊢
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := R2 + 768#64) (by xent))
    (show WrOK (R2 + 768#64) 8 from by with_reducible assumption)) ?_
  xnorm
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 297795584#64, x.lpu2Ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz14a, hz14b, hz14c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e14.symm
      | (rw [e14]; rfl)
      | (simp only [ZsArgsLX8.lpu2, Area.n] at e14 ⊢; lia)
      | simp [e14]⟩
  case hacc => exact hw14
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres14
  obtain ⟨-, -, -, -, hdx14, hr814, hr914, -, -⟩ := hres14
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 37748736#64, x.wscWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz12a, hz12b, hz12c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e12.symm
      | (rw [e12]; rfl)
      | (simp only [ZsArgsLX8.wsc, Area.n] at e12 ⊢; lia)
      | simp [e12]⟩
  case hacc => exact hw12
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres12
  obtain ⟨-, -, -, -, hdx12, hr812, hr912, -, -⟩ := hres12
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 520093696#64, x.llqWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz13a, hz13b, hz13c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e13.symm
      | (rw [e13]; rfl)
      | (simp only [ZsArgsLX8.llq, Area.n] at e13 ⊢; lia)
      | simp [e13]⟩
  case hacc => exact hw13
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres13
  obtain ⟨-, -, -, -, hdx13, hr813, hr913, -, -⟩ := hres13
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 2490368#64, x.longWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz16a, hz16b, hz16c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e16.symm
      | (rw [e16]; rfl)
      | (simp only [ZsArgsPW.tbl3, Area.n] at e16 ⊢; lia)
      | simp [e16]⟩
  case hacc => exact hw16
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres16
  obtain ⟨-, -, -, -, hdx16, hr816, hr916, -, -⟩ := hres16
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 2850816#64, x.maskWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz17a, hz17b, hz17c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e17.symm
      | (rw [e17]; rfl)
      | (simp only [ZsArgsPW.mask, Area.n] at e17 ⊢; lia)
      | simp [e17]⟩
  case hacc => exact hw17
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres17
  obtain ⟨-, -, -, -, hdx17, hr817, hr917, -, -⟩ := hres17
  refine nil_goto_at hB.2.2.2.2.1 rfl ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 1576#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 1576#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.pwmP, x.pwmWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz15a, hz15b, hz15c, rfl, by
    first
      | exact e15.symm
      | (rw [e15]; rfl)
      | (simp only [ZsArgsPW.pwm, Area.n] at e15 ⊢; lia)
      | simp [e15]⟩
  case hacc => exact hw15
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres15
  obtain ⟨-, -, -, -, hdx15, hr815, hr915, -, -⟩ := hres15
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 56623104#64, x.rkWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz19a, hz19b, hz19c, by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp, by
    first
      | exact e19.symm
      | (rw [e19]; rfl)
      | (simp only [ZsArgsPW.rk, Area.n] at e19 ⊢; lia)
      | simp [e19]⟩
  case hacc => exact hw19
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres19
  obtain ⟨-, -, -, -, hdx19, hr819, hr919, -, -⟩ := hres19
  refine nil_goto_at hB.2.2.2.2.2.1 rfl ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 (a := s.regs.r14.toBitVec + 3688#64) (by xent))
    (show RdOK (s.regs.r14.toBitVec + 3688#64) 8 from by with_reducible assumption))) WrM.reg64 ?_
  xnorm
  xrun hk
  xcallH hz with (⟨x.askP, x.askWs⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwC]; xnormt; xent
  case hal => have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => first | exact hdf | rfl
  case hargs => exact ⟨hz18a, hz18b, hz18c, rfl, by
    first
      | exact e18.symm
      | (rw [e18]; rfl)
      | (simp only [ZsArgsPW.ask, Area.n] at e18 ⊢; lia)
      | simp [e18]⟩
  case hacc => exact hw18
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hstk8
  case hret =>
  intro _ hres18
  obtain ⟨-, -, -, -, hdx18, hr818, hr918, -, -⟩ := hres18
  refine nil_goto_at hB.2.2.2.2.2.2 rfl ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 1560#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 1560#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 552#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 552#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 576#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 576#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 1520#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 1520#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 1584#64) (by xent))
    (show WrOK (s.regs.r14.toBitVec + 1584#64) 8 from by with_reducible assumption)) ?_
  xnorm
  refine wpS_add OpRdM.imm (RdM.mem AddrEq.base_disp (MemRd.of_pts32 (a := s.regs.r14.toBitVec + 532#64) (by xent))
      (show RdOK (s.regs.r14.toBitVec + 532#64) 4 from RdOK.of_wr (by with_reducible assumption)))
    (WrM.mem AddrEq.base_disp (MemWr.of_pts32 (a := s.regs.r14.toBitVec + 532#64) (by xent))
      (show WrOK (s.regs.r14.toBitVec + 532#64) 4 from by with_reducible assumption)) ?_
  xnorm
  xrun hk
  ·
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] at *
    xcut .wrap
    · refine ⟨⟨by rw [hsp], ⟨hbx, hbp, h12, h13, h14, h15⟩, by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, rfl, hkept,
        hdx18.trans (hdx19.trans (hdx15.trans (hdx17.trans (hdx16.trans (hdx13.trans (hdx12.trans (hdx14.trans (hdx11.trans (hdx10.trans (hdx9.trans (hdxL.trans (hdx8.trans (hdx7.trans (hdx6.trans
          (hdx5.trans (hdx4.trans (hdx3.trans (hdx2.trans (hdx1.trans hdx))))))))))))))))))),
        hr818.trans (hr819.trans (hr815.trans (hr817.trans (hr816.trans (hr813.trans (hr812.trans (hr814.trans (hr811.trans (hr810.trans (hr89.trans (hr8L.trans (hr88.trans (hr87.trans (hr86.trans
          (hr85.trans (hr84.trans (hr83.trans (hr82.trans (hr81.trans hr8))))))))))))))))))),
        hr918.trans (hr919.trans (hr915.trans (hr917.trans (hr916.trans (hr913.trans (hr912.trans (hr914.trans (hr911.trans (hr910.trans (hr99.trans (hr9L.trans (hr98.trans (hr97.trans (hr96.trans
          (hr95.trans (hr94.trans (hr93.trans (hr92.trans (hr91.trans hr9)))))))))))))))))))⟩,
        haccPW0, by simpa using hrS, hstk16, Side.gen_carry (by lia), hwlen, hwbnd⟩
    · rw [← h14]
      subst hR
      subst hR2
      rw [show x.gen + 1#32 = 0#32 from Side.gen_carry (by lia)] at hm
      simp only [ConLecheX86.F2.Prove.Kept.SecondX.zrC, zwC, Area.zeroed, PinCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase,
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
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, rfl, hkept,
        hdx18.trans (hdx19.trans (hdx15.trans (hdx17.trans (hdx16.trans (hdx13.trans (hdx12.trans (hdx14.trans (hdx11.trans (hdx10.trans (hdx9.trans (hdxL.trans (hdx8.trans (hdx7.trans (hdx6.trans
          (hdx5.trans (hdx4.trans (hdx3.trans (hdx2.trans (hdx1.trans hdx))))))))))))))))))),
        hr818.trans (hr819.trans (hr815.trans (hr817.trans (hr816.trans (hr813.trans (hr812.trans (hr814.trans (hr811.trans (hr810.trans (hr89.trans (hr8L.trans (hr88.trans (hr87.trans (hr86.trans
          (hr85.trans (hr84.trans (hr83.trans (hr82.trans (hr81.trans hr8))))))))))))))))))),
        hr918.trans (hr919.trans (hr915.trans (hr917.trans (hr916.trans (hr913.trans (hr912.trans (hr914.trans (hr911.trans (hr910.trans (hr99.trans (hr9L.trans (hr98.trans (hr97.trans (hr96.trans
          (hr95.trans (hr94.trans (hr93.trans (hr92.trans (hr91.trans hr9)))))))))))))))))))⟩,
        haccPW0, by simpa using hrS⟩
    · rw [← h14]
      subst hR
      subst hR2
      simp only [ConLecheX86.F2.Prove.Kept.SecondX.zrC, zwC, Area.zeroed, PinCellsPW, oPwmBase, oPwmCount, oLongv, oFmask, oCtxTop, oAskBase, oRk, oNq, oNqA, PinCellsLX8, oWsc, oLlq, oArenaLimitApp, oLpu2Tbl, oLpud2N, PinCellsLX, PinCellsE7, oLxBase, oLpuTbl, oLpudN, PinCellsF2, ZsArgsF2.roWordsF2, ZsArgsF2.wrWordsF2', oT2mBase,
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
            (Side.walkOut_done (Side.gen_nocarry (by lia))))))))))))))) ?_
      simp only [Side.WalkDone, oWalkGen]
      xsep hm

end ConLecheX86.Hand.Flush.ZeroSidePW.Side
