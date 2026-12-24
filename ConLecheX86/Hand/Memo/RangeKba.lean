import ConLecheX86.Hand.Memo.RangeT2Helpers
import ConLecheX86.Hand.Memo.TagByte

open Kraken.X64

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
  intro V G en dm dd k lows hk x R ra t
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
  have htacc2 : WrOK x.vi.snd.base2 (8 * x.vi.snd.ws2.length) := htacc.2.1
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  obtain ⟨hJ, hY64, hYlen⟩ := TagByte.idx2 htok.geom htacc.2.2.2.2.2.1 ((((s.regs.r8.toBitVec + (s.regs.rax.toBitVec + (s.regs.r11.toBitVec + s.regs.r10.toBitVec * 1821285621#64) *
      1821285621#64) * 1821285621#64) * 18446744072069020081#64) >>> 38))
  generalize hJe : (((s.regs.r8.toBitVec + (s.regs.rax.toBitVec + (s.regs.r11.toBitVec + s.regs.r10.toBitVec * 1821285621#64) *
      1821285621#64) * 1821285621#64) * 18446744072069020081#64) >>> 38 &&& (x.vi.snd.mask2 >>> 6)) = J at hJ hY64 hYlen ⊢
  clear hJe
  have hgend := geom_end2 htok.geom
  have heb : s.regs.r14.toBitVec + J + 277352448#64 = s.regs.r14.toBitVec + 277352448#64 + BitVec.ofNat 64 J.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm J, ← BitVec.add_assoc]
  have hwT : WrOK (s.regs.r14.toBitVec + J + 277352448#64) 1 := by
    rw [heb]
    have := htacc.2.2.2.2.1
    rw [← h14] at this
    exact this.sub _ 1 (by lia)
  have hrT := RdOK.of_wr hwT
  have hedi : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec) = s.regs.rdi.toBitVec := by
    rw [hr10, kv_w0]
    have he32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hrdi
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hdi]
    lia
  have hY8 : (J <<< 6 + 8#64).toNat = (J <<< 6).toNat + 8 := toNat_add_c (by lia)
  have hY16 : (J <<< 6 + 16#64).toNat = (J <<< 6).toNat + 16 := toNat_add_c (by lia)
  have hY24 : (J <<< 6 + 24#64).toNat = (J <<< 6).toNat + 24 := toNat_add_c (by lia)
  have hY40 : (J <<< 6 + 40#64).toNat = (J <<< 6).toNat + 40 := toNat_add_c (by lia)
  have hr0 : RdOK (x.vi.snd.base2 + J <<< 6) 8 := RdOK.of_wr (slot_wr0 htacc2 (by lia))
  have hr8' : RdOK (x.vi.snd.base2 + J <<< 6 + 8#64) 8 := RdOK.of_wr (slot_wr htacc2 8 (by lia))
  have hr16 : RdOK (x.vi.snd.base2 + J <<< 6 + 16#64) 8 := RdOK.of_wr (slot_wr htacc2 16 (by lia))
  have hr24 : RdOK (x.vi.snd.base2 + J <<< 6 + 24#64) 8 := RdOK.of_wr (slot_wr htacc2 24 (by lia))
  have hr40 : RdOK (x.vi.snd.base2 + J <<< 6 + 40#64) 8 := RdOK.of_wr (slot_wr htacc2 40 (by lia))
  have hrd : (⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec)⟩ : UInt64) = s.regs.rdi := by rw [hedi]
  refine TagByte.wpS_byte (F := ?fb) hJ (by decide) heb ?hb ?_
  case hb => xent
  intro tb
  xrun hk
  ·
    xcutp (.kbobs (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.kbobs (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.kbobs (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.kbobs (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i e0 e1 e2 e3 hu
    rw [getD0] at e0
    rw [rd_word _ (by lia) (show 8 = 8 * 1 from rfl)] at e1
    rw [rd_word _ (by lia) (show 16 = 8 * 2 from rfl)] at e2
    rw [rd_word _ (by lia) (show 24 = 8 * 3 from rfl)] at e3
    have h7 := ult_true hu
    rw [BitVec.toNat_ofNat, hdxS] at h7
    xcutp (.kc (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, by lia, ⟨hY64, hYlen⟩, rfl,
        e0.trans hr10, e1.trans hr11, e2.trans hrax, e3.trans hr8, fun h => absurd h (by lia),
        fun h => absurd h (by lia)⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i e0 e1 e2 e3 hu _
    rw [getD0] at e0
    rw [rd_word _ (by lia) (show 8 = 8 * 1 from rfl)] at e1
    rw [rd_word _ (by lia) (show 16 = 8 * 2 from rfl)] at e2
    rw [rd_word _ (by lia) (show 24 = 8 * 3 from rfl)] at e3
    have h6 := ult_false hu
    rw [BitVec.toNat_ofNat, hdxS] at h6
    xcutp (.kzm4 (J <<< 6) x.vi.snd.ws2)
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, by lia, ⟨hY64, hYlen⟩, rfl,
        rfl, fun _ _ => rfl, fun _ => ⟨e0.trans hr10, e1.trans hr11, e2.trans hrax, e3.trans hr8⟩,
        fun h => absurd h (by lia), fun h => absurd h (by lia), fun h => absurd h (by lia)⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i e0 e1 e2 e3 hu e5
    rw [getD0] at e0
    rw [rd_word _ (by lia) (show 8 = 8 * 1 from rfl)] at e1
    rw [rd_word _ (by lia) (show 16 = 8 * 2 from rfl)] at e2
    rw [rd_word _ (by lia) (show 24 = 8 * 3 from rfl)] at e3
    rw [rd_word _ (by lia) (show 40 = 8 * 5 from rfl)] at e5
    have h6 := ult_false hu
    rw [BitVec.toNat_ofNat, hdxS] at h6
    xcutp (.kz5 (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, by lia, ⟨hY64, hYlen⟩, rfl,
        e0.trans hr10, e1.trans hr11, e2.trans hrax, e3.trans hr8,
        fun _ => e5.trans (kv_zero x t (n := 4) (by lia) (by lia) (by lia) (by lia)).symm,
        fun h => absurd h (by lia)⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.kbobs (J <<< 6))
    · exact ⟨⟨hsp, hrd.trans hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12', h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcxs⟩, ⟨h5, h12⟩, ⟨hY64, hYlen⟩, rfl, hr10, hr11, hrax, hr8⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3.T2
