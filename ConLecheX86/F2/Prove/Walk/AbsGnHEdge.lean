import ConLecheX86.F2.Prove.Walk.AbsGnHRLet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi awrE_tcut proj_tcut)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsGnHCode
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr awrE_cut awrE_grows' letB_words letB_lo letB_bit letB_fvT letB_fvF letB_pair_eq letB_unit_eq rbin_w1)

theorem LS.OK.after_old {V : Tables2} {x : AbnArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hd : (ls.st.decodeE h).isSome) (hrun : awrE x.d x.k h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hlen : ws'.length = aWords) (hmemo : MemoOK (AbsP x.d x.k st') absWalkKind x.gen ws')
    (hst : StampsLe x.gen ws') (hlive : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen ls.ws x.gen ws') :
    LS.OK x S ⟨st', img', vi', ws', ls.nst⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := awrE_grows x.d x.k hls.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hg.2.1, hlen, ⟨hmemo, hls.memo.2.ext hls.img.wf hg.2.1 hok.wf⟩, hst,
    fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne), hls.fix⟩, hg.2.2, hg.2.1⟩

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_binE {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.binE ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hrsi, hr1, h12, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkb, hw2, hlen3⟩ : (x.st.decodeE ty).isSome ∧ (x.st.decodeE b).isSome ∧ ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b ∧ hOf t + 2 < ls.img.us.length := by
    rcases hview with hv | hv
    · obtain ⟨-, hfo, -, -⟩ := node_words hls.img (hls.ext.viewE? hv)
      have hfo2 : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo.2
      obtain ⟨k1, k2⟩ := kids_lam hwf hv
      exact ⟨k1, k2, hfo2, rbin_w1 hls.img (hls.ext.viewE? hv)⟩
    · obtain ⟨-, hfo, -, -⟩ := node_words hls.img (hls.ext.viewE? hv)
      have hfo2 : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo.2
      obtain ⟨k1, k2⟩ := kids_forallE hwf hv
      exact ⟨k1, k2, hfo2, rbin_w1 hls.img (hls.ext.viewE? hv)⟩
  obtain ⟨-, -, hd1⟩ := awrE_grows' hwf hkt hr1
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
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hb : ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 2048#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : absTCut ls.st x.d b = true := cutT hcut hls.img hvb (by assumption) hb
      xcut (.binB ty b s.regs.r12.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hc1, hr1, rfl, ?_, ?_, Ext.refl _, hd1, hls⟩
        · rw [hrdi]; exact awrE_tcut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : (ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 2048#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : absTCut ls.st x.d b = false := cutF hcut hls.img hvb (by assumption) hb
      xcallHe hc.old with (AbnArgs.sub x ls).toAbsArgs (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ Wn.NumCells s.regs.r14.toBitVec ls.nst ∗ R
      case hd => lia
      case hmem =>
        simp only [absGoHC, AbnArgs.sub, StoreCells2, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGoHC, AbnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, hk32, by rw [hrdi]; exact hb32.2.2,
          by rw [hrdi]; exact hdb, by rw [hrsi]; exact hc1, by rw [hrdi]; exact absHCut_false hcF (absHCut_8 hcut), hls.len, hnw, hls.memo.1,
          hls.stamps, hlim.1, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [absGoHC, AbnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA.1⟩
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
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun ws' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [AbnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_old hls hdb hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [AbnArgs.sub, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.binB ty b s.regs.r12.toBitVec.toNat ls.st ⟨st', img', vi', ws', ls.nst⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hc1, hr1, rfl, ?_, ?_, hX, isSome_ext hX hd1, hOK⟩
          · rw [hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letE {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.letE ty v b ty' v' st1 ls) := by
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
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hb : ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 &&& 2048#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : absTCut ls.st x.d b = true := cutT hcut hls.img hvb (by assumption) hb
      xcut (.letB ty v b ty' v' st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv',
          hty32, hv32, hls⟩
        · rw [hrdi]; exact awrE_tcut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : (ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 &&& 2048#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : absTCut ls.st x.d b = false := cutF hcut hls.img hvb (by assumption) hb
      xcallHe hc.old with (AbnArgs.sub x ls).toAbsArgs (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ Wn.NumCells s.regs.r14.toBitVec ls.nst ∗ R
      case hd => lia
      case hmem =>
        simp only [absGoHC, AbnArgs.sub, StoreCells2, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGoHC, AbnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, hk32, by rw [hrdi]; exact hb32.2.2,
          by rw [hrdi]; exact hdb, by rw [hrsi]; exact hc1, by rw [hrdi]; exact absHCut_false hcF (absHCut_8 hcut), hls.len, hnw, hls.memo.1,
          hls.stamps, hlim.1, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [absGoHC, AbnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA.1⟩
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
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun ws' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [AbnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_old hls hdb hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [AbnArgs.sub, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' v' st1 ls.st ⟨st', img', vi', ws', ls.nst⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, Ext.trans hx1 hX, hX,
            isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

end ConLecheX86.F2.Prove.Walk.AbsGnH
