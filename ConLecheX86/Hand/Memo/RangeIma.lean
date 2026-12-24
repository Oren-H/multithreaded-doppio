import ConLecheX86.Hand.Memo.RangeT2Helpers
import ConLecheX86.Hand.Memo.RangeKba

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T2
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  lia

variable [XHost]

/-- `xgen_and m as Y with h`: generalize the first subterm `_ &&& m` of the goal to `Y`, with `h : _ &&& m = Y`. -/
elab "xgen_and " m:term " as " y:ident " with " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let mE ← Lean.instantiateMVars (← Lean.Elab.Term.elabTerm m none)
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some e := t.find? (fun e => e.isAppOfArity ``HAnd.hAnd 6 && e.appArg! == mE)
    | throwError "xgen_and: no subterm `_ &&& {mE}` in the goal"
  let stx ← Lean.Elab.Term.exprToSyntax e
  Lean.Elab.Tactic.evalTactic (← `(tactic| generalize $h:ident : $stx = $y:ident))

/-- **A hit in the first table**: a slot whose three key words are the call's key holds the memo-free answer of
the call in its word 3, the store unchanged. -/
theorem hit1_res {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) {Y : BitVec 64}
    (htok : TblOK x.st x.vi.2) (hwf : x.st.WF) (hrdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hcx : t.regs.rcx.toBitVec.toNat < satLbr) (hY : Y.toNat % 32 = 0)
    (hkey : KeyOK x t (x.vi.2.ws.getD (Y.toNat / 8) 0) (x.vi.2.ws.getD (Y.toNat / 8 + 1) 0)
      (x.vi.2.ws.getD (Y.toNat / 8 + 2) 0)) :
    instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
      some ((x.vi.2.ws.getD (Y.toNat / 8 + 3) 0).toNat, x.st) := by
  have hm0 : IMInv x.st x.vi.2.ws := (iminv_iff x.st x.vi.2.ws).mpr (htok.inv1 hwf)
  have e0 : slotW x.vi.2.ws (Y.toNat / 32) 0 = (x.vi.2.ws.getD (Y.toNat / 8) 0).toNat := by
    unfold slotW; rw [show 4 * (Y.toNat / 32) + 0 = Y.toNat / 8 by lia]
  have e : ∀ c, slotW x.vi.2.ws (Y.toNat / 32) c = (x.vi.2.ws.getD (Y.toNat / 8 + c) 0).toNat := by
    intro c; unfold slotW; rw [show 4 * (Y.toNat / 32) + c = Y.toNat / 8 + c by lia]
  have hk : imKeyN t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat (vsN x) =
      some (slotW x.vi.2.ws (Y.toNat / 32) 0, slotW x.vi.2.ws (Y.toNat / 32) 1, slotW x.vi.2.ws (Y.toNat / 32) 2) := by
    rw [e0, e 1, e 2]; exact hkey
  have := IMInv.hit hm0 hrdi hcx (vsN_lt x) hk
  rw [e 3, vsN_length] at this
  exact this

set_option maxHeartbeats 4000000 in
theorem r_ima : r_ima_stmt := by
  intro V G en dm dd k lows hk x R ra t
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hL, hcx'⟩, hk4, hkey⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hgeo := htok.geom
  have hgend := geom_end1 hgeo
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  simp only [MemF, tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
  xrun hk
  xgen_and (x.vi.snd.mask >>> 5) as J with hJe
  obtain ⟨hJ, hY32, hYlen⟩ : J.toNat < 524288 ∧ (J <<< 5).toNat % 32 = 0 ∧ (J <<< 5).toNat + 32 ≤ 8 * x.vi.snd.ws.length := by
    rw [← hJe]; exact TagByte.idx1 hgeo htacc.2.2.2.2.2.1 _
  clear hJe
  have heb : s.regs.r14.toBitVec + J + 276828160#64 = s.regs.r14.toBitVec + 276828160#64 + BitVec.ofNat 64 J.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm J, ← BitVec.add_assoc]
  have hwT : WrOK (s.regs.r14.toBitVec + J + 276828160#64) 1 := by
    rw [heb]
    have := htacc.2.2.2.1
    rw [← h14] at this
    exact this.sub _ 1 (by lia)
  have hrT := RdOK.of_wr hwT
  have hY8 : (J <<< 5 + 8#64).toNat = (J <<< 5).toNat + 8 := toNat_add_c (by lia)
  have hY16 : (J <<< 5 + 16#64).toNat = (J <<< 5).toNat + 16 := toNat_add_c (by lia)
  have hY24 : (J <<< 5 + 24#64).toNat = (J <<< 5).toNat + 24 := toNat_add_c (by lia)
  have hr0 : RdOK (x.vi.snd.base + J <<< 5) 8 := RdOK.of_wr (slot_wr0 htacc' (by lia))
  have hr8 : RdOK (x.vi.snd.base + J <<< 5 + 8#64) 8 := RdOK.of_wr (slot_wr htacc' 8 (by lia))
  have hr16 : RdOK (x.vi.snd.base + J <<< 5 + 16#64) 8 := RdOK.of_wr (slot_wr htacc' 16 (by lia))
  have hr24 : RdOK (x.vi.snd.base + J <<< 5 + 24#64) 8 := RdOK.of_wr (slot_wr htacc' 24 (by lia))
  refine TagByte.wpS_byte (F := ?fb) hJ (by decide) heb ?hb ?_
  case hb => xent
  intro tb
  xstep 11
  ·
    xrun hk
    xcutp (.miss1 (J <<< 5))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcx'⟩, hk4, hkey, ⟨hY32, hYlen⟩, rfl⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.miss1 (J <<< 5))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcx'⟩, hk4, hkey, ⟨hY32, hYlen⟩, rfl⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.miss1 (J <<< 5))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcx'⟩, hk4, hkey, ⟨hY32, hYlen⟩, rfl⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    xcutp (.miss1 (J <<< 5))
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, Kept.intro, hF, hL, hcx'⟩, hk4, hkey, ⟨hY32, hYlen⟩, rfl⟩
    · have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm
  ·
    rename_i hh0 hh1 hh2
    rw [getD0] at hh0
    rw [rd_word _ (by lia) (show 8 = 8 * 1 from rfl)] at hh1
    rw [rd_word _ (by lia) (show 16 = 8 * 2 from rfl)] at hh2
    rw [← hh0, ← hh1, ← hh2] at hkey
    have hres := hit1_res x t htok hok.wf hrdi hcx' hY32 hkey
    refine TagByte.wpS_front (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (F := ?ff) ?hf ?_
    case hf => xent
    refine X86WP.wpS_ret (ra := ra.toBitVec) ?_ ?_ ?_
    · xnormt
      exact MemRd.of_pts64 (entails_refl _)
    · xnormt
      exact hrR
    xnormt
    refine X86WP.Loop.exit_end (fun m hm => ?_)
    refine rng_retN x.st x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 hdd ?_ ?_ ?_ Kept.intro
      ⟨?_, hok, hvok, hvacc, Grow2.refl _, hlen, TabOutN.same _ _ _ _⟩ ?_
    · xnormt
      rw [hsp]
    · xnormt
      exact hdf
    · unfold Kraken.X64.SysV.SavedRegs
      xnormt
      exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · xnormt
      rw [rd_word _ (by lia) (show 24 = 8 * 3 from rfl)]
      exact hres
    · xnormt
      rw [← hsp, ← h14, ← h15, cells_vi]
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCellsE, tblCellsD, tbl1Cells, tbl2Cells, tbl3Cells, tagCells]
      xsep hm

end ConLecheX86.F2.Prove.Kept.RangeMF3.T2
