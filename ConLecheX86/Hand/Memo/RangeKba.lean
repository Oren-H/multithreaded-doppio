import ConLecheX86.Hand.Memo.RangeT2Helpers

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T2
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

open Lean Elab Tactic Meta X86WP.Loop.Tac in
/-- `xcutp j`: as `xcut j`, without its definitional `dsimp only` step: the cut's entries reduced, `Flat`,
`SavedRegs` and `MemF` unfolded, then the state normaliser, which reduces the projections of the state record
one at a time with their own proofs. -/
elab "xcutp " j:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some C := tableOf? t | throwError "xcutp: the goal names no cut table"
  let Cs ← Term.exprToSyntax C
  let m := mkIdent `m; let hm := mkIdent `hm
  evalTactic (← `(tactic|
    refine X86WP.Loop.exit_cut (C := $Cs) $j rfl (fun $m $hm => ⟨?pre, ?mem, ?meas⟩)))
  let gs ← getGoals
  let ctx ← X86WP.Tac.mkNormCtx
  let mut out := #[]
  for g' in gs do
    let g'' ← g'.withContext (reduceGoal C g')
    setGoals [g'']
    evalTactic (← `(tactic| try unfold Flat))
    evalTactic (← `(tactic| try unfold Kraken.X64.SysV.SavedRegs))
    evalTactic (← `(tactic| try unfold MemF))
    for g3 in ← getGoals do
      match ← g3.withContext (X86WP.Tac.normTarget ctx g3) with
      | some g4 => out := out.push g4
      | none => pure ()
  setGoals out.toList

set_option maxHeartbeats 4000000 in
theorem r_kba : r_kba_stmt := by
  intro V G dm dd k hk x R ra t
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcxs⟩, ⟨h5, h12⟩, hr10, hr11, hrax, hr8⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12', h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have htacc2 : WrOK x.vi.snd.base2 (8 * x.vi.snd.ws2.length) := htacc.2
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  simp only [MemF, tblCells, tbl1Cells, tbl2Cells]
  xrun hk
  obtain ⟨hY64, hYlen⟩ := slot2_in htok.geom (((s.regs.r8.toBitVec + (s.regs.rax.toBitVec + (s.regs.r11.toBitVec + s.regs.r10.toBitVec * 1821285621#64) *
      1821285621#64) * 1821285621#64) * 18446744072069020081#64) >>> 32)
  have hgend := geom_end2 htok.geom
  generalize hYe : (((s.regs.r8.toBitVec + (s.regs.rax.toBitVec + (s.regs.r11.toBitVec + s.regs.r10.toBitVec * 1821285621#64) *
      1821285621#64) * 1821285621#64) * 18446744072069020081#64) >>> 32 &&& x.vi.snd.mask2) = Y at hY64 hYlen ⊢
  clear hYe
  have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := toNat_add_c (by omega)
  have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := toNat_add_c (by omega)
  have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := toNat_add_c (by omega)
  have hY40 : (Y + 40#64).toNat = Y.toNat + 40 := toNat_add_c (by omega)
  have hr0 : RdOK (x.vi.snd.base2 + Y) 8 := RdOK.of_wr (slot_wr0 htacc2 (by omega))
  have hr8' : RdOK (x.vi.snd.base2 + Y + 8#64) 8 := RdOK.of_wr (slot_wr htacc2 8 (by omega))
  have hr16 : RdOK (x.vi.snd.base2 + Y + 16#64) 8 := RdOK.of_wr (slot_wr htacc2 16 (by omega))
  have hr24 : RdOK (x.vi.snd.base2 + Y + 24#64) 8 := RdOK.of_wr (slot_wr htacc2 24 (by omega))
  have hr40 : RdOK (x.vi.snd.base2 + Y + 40#64) 8 := RdOK.of_wr (slot_wr htacc2 40 (by omega))
  xrun hk
  ·
    xcutp (.kbobs Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm
  ·
    xcutp (.kbobs Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm
  ·
    xcutp (.kbobs Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm
  ·
    xcutp (.kbobs Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm
  ·
    rename_i e0 e1 e2 e3 hu
    rw [getD0] at e0
    rw [rd_word _ (by omega) (show 8 = 8 * 1 from rfl)] at e1
    rw [rd_word _ (by omega) (show 16 = 8 * 2 from rfl)] at e2
    rw [rd_word _ (by omega) (show 24 = 8 * 3 from rfl)] at e3
    have h7 := ult_true hu
    rw [BitVec.toNat_ofNat, hdxS] at h7
    xcutp (.kc Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, by omega, ⟨hY64, hYlen⟩, rfl,
        e0.trans hr10, e1.trans hr11, e2.trans hrax, e3.trans hr8, fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm
  ·
    rename_i e0 e1 e2 e3 hu _
    rw [getD0] at e0
    rw [rd_word _ (by omega) (show 8 = 8 * 1 from rfl)] at e1
    rw [rd_word _ (by omega) (show 16 = 8 * 2 from rfl)] at e2
    rw [rd_word _ (by omega) (show 24 = 8 * 3 from rfl)] at e3
    have h6 := ult_false hu
    rw [BitVec.toNat_ofNat, hdxS] at h6
    xcutp (.kzm4 Y x.vi.snd.ws2)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, by omega, ⟨hY64, hYlen⟩, rfl,
        rfl, fun _ _ => rfl, fun _ => ⟨e0.trans hr10, e1.trans hr11, e2.trans hrax, e3.trans hr8⟩,
        fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm
  ·
    rename_i e0 e1 e2 e3 hu e5
    rw [getD0] at e0
    rw [rd_word _ (by omega) (show 8 = 8 * 1 from rfl)] at e1
    rw [rd_word _ (by omega) (show 16 = 8 * 2 from rfl)] at e2
    rw [rd_word _ (by omega) (show 24 = 8 * 3 from rfl)] at e3
    rw [rd_word _ (by omega) (show 40 = 8 * 5 from rfl)] at e5
    have h6 := ult_false hu
    rw [BitVec.toNat_ofNat, hdxS] at h6
    xcutp (.kz5 Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, by omega, ⟨hY64, hYlen⟩, rfl,
        e0.trans hr10, e1.trans hr11, e2.trans hrax, e3.trans hr8,
        fun _ => e5.trans (kv_zero x t (n := 4) (by omega) (by omega) (by omega) (by omega)).symm,
        fun h => absurd h (by omega)⟩
    · simp only [tblCells, tbl1Cells, tbl2Cells]
      xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3.T2
