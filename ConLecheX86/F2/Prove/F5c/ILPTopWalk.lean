import ConLecheX86.F2.Prove.F5c.ILPTopCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)

namespace ConLecheX86.F2.Prove.F5c.ILPTop

variable [XHost]

/-- `top_ret` with the area as its lower part, the return slot and the three words the entry pushed. -/
theorem top_ret2 {V : Tables2} {p : Prop} {x : LPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (a b c : BitVec 64)
    (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ (p → LiveFrom 0 x.gen x.ws gen' ws'))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
        (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ b) ∗
            ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ c)))))) ∗ R)) :
    (ilpPC V p).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine top_ret st' img' vi' gen' ws' hrsp hdf hsaved hkept hres (Satisfies.mono ?_ hm)
  rw [lpMem_eq]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (ConLecheX86.Prove.F5c.ILPTop.stack_close hfit a b c)))))))

/-- A give-up of the walk. -/
theorem top_exh {V : Tables2} {p : Prop} {x : LPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ilpPC V p).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

set_option maxHeartbeats 4000000 in
theorem r_walk {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) .walk := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdfs, hkept, hF, -, hl⟩, hne⟩ := hpre
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, hlim, hfit⟩,
    ⟨hacc, hvacc, hLacc, hwacc, harea⟩, hal⟩ := id hF
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  rw [← hrsp] at hfit harea hal
  rw [← h14] at hwS
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) hfit
  rw [ilpC_pre, lpMem_eq, ConLecheX86.Prove.F5c.ILPTop.walkCells_eq, ← hrsp, ← h14, ← h15,
    ConLecheX86.Prove.F5c.ILPTop.stack4 hfit]
  simp only [StoreCells2]
  clear hks hvs hn hwB hwA hwL hwP hacc hE
  xrun hk
  ·
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
      simp only [decide_eq_false_iff_not] at h4; lia
    have hb := memo_bump hsl hnc
    xcut (.begun (x.gen + 1#32) x.ws)
    · exact ⟨by rw [← hrsp] <;> rfl, hrdi, hrsi, hrdx, hrcx, h13, h14, h15, hdfs, hkept, hF, hl, hlen,
        hb.1 _ kILP (by decide), hb.2.1, LiveFrom.bump (by decide) hsl hnc, hne⟩
    · rw [pushed3_eq, tCells_eq, ConLecheX86.Prove.F5c.ILPTop.walkCells_eq, ← hrsp, ← hbx, ← hbp, ← h12, ← h14,
        ← h15]
      simp only [StoreCells2]
      xsep hm
  ·
    have hwr := memo_wrap hlen
    xcallRe hw with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs)
    case room => exact 8
    case frame =>
      exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ x.L.cells ∗
        LimitCell s.regs.r14.toBitVec x.lim ∗ StackCells x.lo (s.regs.rsp.toBitVec - 32#64) ∗ R
    case hroom => lia
    case hD => decide
    case hmem =>
      rw [Wrap.wrapC_pre]
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2]
      rw [show s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdfs
    case hargs => exact ⟨hlen, hwb⟩
    case hacc => exact ⟨hwacc, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', hdx', hcx', -, -⟩ := hres
      rw [ConLecheX86.Prove.F5c.ILPTop.wrapC_post]
      xrun hk
      xcut (.begun 1#32 (clearStamps x.ws))
      · exact ⟨by rw [← hrsp] <;> rfl, hrdi, hrsi, hrdx, hcx'.trans hrcx, h13, h14, h15, rfl, hkept, hF, hl,
          (length_clearStamps _).trans hlen, hwr.1 _ kILP (by decide), hwr.2.1,
          LiveFrom.wrap (by decide) hlen, hne⟩
      · rw [pushed3_eq, tCells_eq, ConLecheX86.Prove.F5c.ILPTop.walkCells_eq, ← hrsp, ← hbx, ← hbp, ← h12, ← h14,
          ← h15]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_begun {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (hgo : (ilpGoPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams_go"))
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.begun g ws) := by
  xenter hk
  obtain ⟨hsp, hbx, hbp, h12, hcx, h13, h14, h15, hdf, hkept, hF, hl, hwl, hmemo, hsg, hlv, hne⟩ := hpre
  obtain ⟨hdft, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcxt, ⟨E, hE⟩, hlim, hfit⟩,
    ⟨hacc, hvacc, hLacc, hwacc, harea⟩, hal⟩ := id hF
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) hfit
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [pushed3_eq, tCells_eq, ConLecheX86.Prove.F5c.ILPTop.walkCells_eq, ht, ConLecheX86.Prove.F5c.ILPTop.a24_8,
    ConLecheX86.Prove.F5c.ILPTop.a24_16, ConLecheX86.Prove.F5c.ILPTop.a24_24, ConLecheX86.Prove.F5c.ILPTop.a24_32]
  xrun hk
  xcallRe hgo with ({ x with gen := g, ws := ws } : LPArgs V)
  case room => exact 8
  case frame =>
    exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case hroom => lia
  case hD => decide
  case hmem =>
    rw [goC_pre, lpMem_eq, ConLecheX86.Prove.F5c.ILPTop.walkCells_eq]
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, ConLecheX86.Prove.F5c.ILPTop.sub8_lit]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = t.regs.rcx.toBitVec.toNat := by
      rw [hcx]; exact zext32 hcxt
    refine ⟨⟨hok, hvok, hLok, hwl, hwb, hsg⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show LPTabDec x.st (lpTabOf g ws)
      rw [lpTabOf_dead hmemo]; exact LPTabDec.empty _
    · show s.regs.rbx.toBitVec = ULoc.addr s.regs.r15.toBitVec _ _
      rw [hbx, h15]; exact hks
    · show s.regs.rbp.toBitVec = ULoc.addr s.regs.r15.toBitVec _ _
      rw [hbp, h15]; exact hvs
    · show s.regs.r12.toBitVec.toNat = _
      rw [h12]; exact hn
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat < 2 ^ 32
      rw [hrdi]; exact hcxt
    · show ∃ E, x.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = some E
      rw [hrdi]; exact ⟨E, hE⟩
    · show x.st.hasLP (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = true
      rw [hrdi]; exact hl
    · refine ⟨hlim, ?_⟩
      show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8).toNat
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ x.L.acc ∧
      WrOK x.wbase (8 * aWords) ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8)
    rw [h14, h15, hsp, ConLecheX86.Prove.F5c.ILPTop.sub24_8']
    exact ⟨hacc, hvacc, hLacc, hwacc, harea.below (n := 32) hfit⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
    replace hm' := ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb
      (ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb hm')))
    exact Runs.done (Or.inl (top_exh hg (h14'.trans h14) (h15'.trans h15) hdf'
      (ConLecheX86.Prove.F5c.ILPTop.kept_trans hkept hk') hm'))
  case hret =>
    intro s' _
    simp only [ilpGoPC]
    refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun st' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun img' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun vi' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun ws' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hstep, hlen', hsl', -, hlv'⟩ := hφ
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hr16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hr24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    have e : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = t.regs.rcx.toBitVec.toNat := by
      rw [hcx]; exact zext32 hcxt
    refine top_ret2 st' img' vi' g ws' t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec hfit ?_ rfl
      ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ⟨?_, hok', hvok', by rw [← h14]; exact hvacc', hstep, hlen', hsl',
        fun hp => hlv.trans (hlv' hp)⟩ ?_
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact wt_of_go_min (ws' := ws') hl hLok.1 hne hmemo (by rw [← e]; exact hrun)
    · rw [ht, ConLecheX86.Prove.F5c.ILPTop.a24_8, ConLecheX86.Prove.F5c.ILPTop.a24_16,
        ConLecheX86.Prove.F5c.ILPTop.a24_24, ConLecheX86.Prove.F5c.ILPTop.a24_32,
        ConLecheX86.Prove.F5c.ILPTop.walkCells_eq, ← h14, ← h15]
      simp only [lpMem_eq, ConLecheX86.Prove.F5c.ILPTop.walkCells_eq] at hm
      xsep hm

end ConLecheX86.F2.Prove.F5c.ILPTop
