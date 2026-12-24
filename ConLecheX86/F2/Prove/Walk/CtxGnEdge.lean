import ConLecheX86.F2.Prove.Walk.CtxGnRLet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode

open ConLecheX86.F2.Prove.Walk.CtxGo (clE_go clE_cut clE_old cl_leaf cl_fvar_in cl_fvar_far cl_fvar_out cl_app_run cl_lam_run cl_forallE_run cl_letE_run cl_proj_run cl_app_same cl_lam_same
  cl_forallE_same cl_letE_same cl_proj_same internE2_self)
open ConLecheX86.F2.Prove.Walk.CtxGo (clE_grows' low_lt ClP.mono)

open ConLecheX86.F2.Prove.Walk.CtxGo (rbin_w1 letB_words letB_lo letB_bit letB_fvT letB_fvF letB_pair_eq letB_unit_eq)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_binE {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.binE ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hrsi, hr1, h12, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkb, hw2, hlen3, hsub⟩ : (x.st.decodeE ty).isSome ∧ (x.st.decodeE b).isSome ∧ ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b ∧ hOf t + 2 < ls.img.us.length ∧
      Nest (GnArgs.sub x ls).toCtxArgs t.regs.r14.toBitVec b (cOf t + 1) := by
    rcases hview with hv | hv
    · obtain ⟨-, hfo, -, -⟩ := node_words hls.img (hls.ext.viewE? hv)
      have hfo2 : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo.2
      obtain ⟨k1, k2⟩ := kids_lam hwf hv
      exact ⟨k1, k2, hfo2, rbin_w1 hls.img (hls.ext.viewE? hv),
        hk32.2.subN hls (hk32.2.view hv) (by simp [Node.kids]) (kids_lam hk32.2.bok.wf (hk32.2.view hv)).2 (Nat.le_refl _)⟩
    · obtain ⟨-, hfo, -, -⟩ := node_words hls.img (hls.ext.viewE? hv)
      have hfo2 : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo.2
      obtain ⟨k1, k2⟩ := kids_forallE hwf hv
      exact ⟨k1, k2, hfo2, rbin_w1 hls.img (hls.ext.viewE? hv),
        hk32.2.subN hls (hk32.2.view hv) (by simp [Node.kids]) (kids_forallE hk32.2.bok.wf (hk32.2.view hv)).2 (Nat.le_refl _)⟩
  obtain ⟨-, -, hd1⟩ := clE_grows' hwf hkt hr1
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hb32 := kid_facts2 hls.img hdb
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have hc1 := edge_lim hcc
  have hrdi := letB_lo (j := 2) hbx hw2 hb32.2.2
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hlow : b < x.low.toNat := low_lt hrdi ‹BitVec.ult _ x.low = true›
      xcut (.binB ty b s.regs.r12.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hc1, hr1, rfl, ?_, ?_, Ext.refl _, hd1, hls⟩
        · rw [hrdi]; exact clE_old hk32.2.low hlow
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : fvCut ls.st b = true := letB_fvT hls.img hvb hb
      xcut (.binB ty b s.regs.r12.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hc1, hr1, rfl, ?_, ?_, Ext.refl _, hd1, hls⟩
        · rw [hrdi]; exact clE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : (ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : fvCut ls.st b = false := letB_fvF hls.img hvb hb
      xcallHe hc.old with (GnArgs.sub x ls) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [ctxGnC, gnC, GnArgs.sub, StoreCells2, CxCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrdi, hrsi]; exact hsub⟩, by rw [hrdi]; exact hb32.2.2,
          by rw [hrdi]; exact hdb, by rw [hrsi]; exact hc1, by rw [hrdi]; exact hcF, hls.len, hnw, hls.memo,
          hls.stamps, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun gen' => letB_openE fun ws' => letB_openE fun pw' => letB_openE fun c' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
        simp only [GnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdb hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GnArgs.sub, CxCells, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.binB ty b s.regs.r12.toBitVec.toNat ls.st ⟨st', img', vi', ws', pw', gen', c'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hc1, hr1, rfl, ?_, ?_, hX, isSome_ext hX hd1, hOK⟩
          · rw [clE_go hcF hls.img.wf hdb hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letE {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.letE ty v b ty' v' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hrsi, hr1, hr2, h12', hx1, hd1, hdv', hty32, hv32, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hb32 := kid_facts2 hls.img hdb
  obtain ⟨-, -, hw6, -, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have hc1 := edge_lim hcc
  have hrdi := letB_lo (j := 6) hbx hw6 hb32.2.2
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hlow : b < x.low.toNat := low_lt hrdi ‹BitVec.ult _ x.low = true›
      xcut (.letB ty v b ty' v' st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv',
          hty32, hv32, hls⟩
        · rw [hrdi]; exact clE_old hk32.2.low hlow
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : fvCut ls.st b = true := letB_fvT hls.img hvb hb
      xcut (.letB ty v b ty' v' st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv',
          hty32, hv32, hls⟩
        · rw [hrdi]; exact clE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : (ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : fvCut ls.st b = false := letB_fvF hls.img hvb hb
      xcallHe hc.old with (GnArgs.sub x ls) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [ctxGnC, gnC, GnArgs.sub, StoreCells2, CxCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrdi]; exact hk32.2.subN hls (hk32.2.view hv) (by simp [Node.kids]) (kids_letE hk32.2.bok.wf (hk32.2.view hv)).2.2 (by rw [hrsi]; exact Nat.le_refl _)⟩, by rw [hrdi]; exact hb32.2.2,
          by rw [hrdi]; exact hdb, by rw [hrsi]; exact hc1, by rw [hrdi]; exact hcF, hls.len, hnw, hls.memo,
          hls.stamps, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun gen' => letB_openE fun ws' => letB_openE fun pw' => letB_openE fun c' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
        simp only [GnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdb hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GnArgs.sub, CxCells, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' v' st1 ls.st ⟨st', img', vi', ws', pw', gen', c'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, Ext.trans hx1 hX, hX,
            isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [clE_go hcF hls.img.wf hdb hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

end ConLecheX86.F2.Prove.Walk.CtxGn
