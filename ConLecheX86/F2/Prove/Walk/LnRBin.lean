import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoRBin
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln
export ConLecheX86.F2.Prove.Walk.LiftGo (binR2_tag binR2_kid binR2_lbr binR2_u2 binR2_kids)
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_binB {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.binB ty b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, h12, hb, hrdi32, hext, hdty, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs hls.grow.keep
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by lia
  have hmk : mk ≤ dd - 48 := by lia
  have hty32 : ty' < 2 ^ 32 := binR_lt32 hls.img.wf hdty
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, binR_split _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨⟨res, hhdr⟩, -, hspan, -⟩ := node_words hiok hv
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    obtain ⟨hwf1, hx1, -⟩ := lwE_grows' hwf kt hty
    obtain ⟨-, -, hd2⟩ := lwE_grows' hwf1 (isSome_ext hx1 kb) hb
    have hj : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by
      have := Node.units_pos (.e (.lam ty b))
      have hs' : hOf t + (Node.e (.lam ty b)).units ≤ x.img.us.length := hspan
      rw [hbx, hls.grow.len]; lia
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 6#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [binR2_tag, hbx]
      simp only [hdrAt]
      rw [hls.grow.old _ (by rw [hiok.top]; exact binR_top hwf hv)]
      rw [← hdrAt, hhdr.tag]; rfl
    as_aux_lemma =>
      have E := fun (_ : Unit) => (⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hv, hty, h12, hb⟩, ⟨hrdi32, hext, hdty, hls, hacc', hwf, hty32, ht, hq⟩, ⟨hal0, hhdr, hspan, hkid, hty_lt, hb_lt, kt, kb, hwf1⟩, ⟨hx1, hd2⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
      clear hsp h13 h14 h15 hdf hkept hal hlim1 hdd hlim hr13 ham hh32 hc0 hhd hcut hacc hwA hnw hstk hiok hbx hbp hv hty h12 hb hrdi32 hext hdty hls hacc' hwf hty32 ht hq hal0 hhdr hspan hkid hty_lt hb_lt kt kb hwf1 hx1 hd2
      xrun hk
      all_goals obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hv, hty, h12, hb⟩, ⟨hrdi32, hext, hdty, hls, hacc', hwf, hty32, ht, hq⟩, ⟨hal0, hhdr, hspan, hkid, hty_lt, hb_lt, kt, kb, hwf1⟩, ⟨hx1, hd2⟩⟩ := E ()
      xcallHe (hc.lam.mono_room (d' := dd - 48) hmk (by lia)) with
        (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ LnCells s.regs.r14.toBitVec x.lim ls.nst ∗ R
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, LnCells]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
      case hacc => exact hacc'
      case hstk => exact binR_stk hstk hq h48 hd64
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
          kept_trans hkept hk'⟩ hm' ?_))
        xaf
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine binR_openE fun st' => binR_openE fun img' => binR_pure fun hφ => ?_
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.nst⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
          · rw [lw_lam_run hv hty_lt hb_lt hc0 hty hb]; exact hmk'
          · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.lam hmk' hls.img hok' hgr' hls.vok)
              hls.vacc hgr'
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          simp only [StoreCells2, HotCellsApp2, HotCells, LnCells] at hm
          xnormt
          xsep hm
  ·
    obtain ⟨⟨res, hhdr⟩, -, hspan, -⟩ := node_words hiok hv
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    obtain ⟨hwf1, hx1, -⟩ := lwE_grows' hwf kt hty
    obtain ⟨-, -, hd2⟩ := lwE_grows' hwf1 (isSome_ext hx1 kb) hb
    have hj : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by
      have := Node.units_pos (.e (.forallE ty b))
      have hs' : hOf t + (Node.e (.forallE ty b)).units ≤ x.img.us.length := hspan
      rw [hbx, hls.grow.len]; lia
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [binR2_tag, hbx]
      simp only [hdrAt]
      rw [hls.grow.old _ (by rw [hiok.top]; exact binR_top hwf hv)]
      rw [← hdrAt, hhdr.tag]; rfl
    have hX6 : (BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 6#8) = false := by
      rw [hX]; decide
    as_aux_lemma =>
      have E := fun (_ : Unit) => (⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hv, hty, h12, hb⟩, ⟨hrdi32, hext, hdty, hls, hacc', hwf, hty32, ht, hq⟩, ⟨hal0, hhdr, hspan, hkid, hty_lt, hb_lt, kt, kb, hwf1⟩, ⟨hx1, hd2⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
      clear hsp h13 h14 h15 hdf hkept hal hlim1 hdd hlim hr13 ham hh32 hc0 hhd hcut hacc hwA hnw hstk hiok hbx hbp hv hty h12 hb hrdi32 hext hdty hls hacc' hwf hty32 ht hq hal0 hhdr hspan hkid hty_lt hb_lt kt kb hwf1 hx1 hd2
      xrun hk
      all_goals obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hv, hty, h12, hb⟩, ⟨hrdi32, hext, hdty, hls, hacc', hwf, hty32, ht, hq⟩, ⟨hal0, hhdr, hspan, hkid, hty_lt, hb_lt, kt, kb, hwf1⟩, ⟨hx1, hd2⟩⟩ := E ()
      xcallHe (hc.pi.mono_room (d' := dd - 48) hmk (by lia)) with
        (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ LnCells s.regs.r14.toBitVec x.lim ls.nst ∗ R
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, LnCells]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
      case hacc => exact hacc'
      case hstk => exact binR_stk hstk hq h48 hd64
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
          kept_trans hkept hk'⟩ hm' ?_))
        xaf
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine binR_openE fun st' => binR_openE fun img' => binR_pure fun hφ => ?_
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.nst⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
          · rw [lw_forallE_run hv hty_lt hb_lt hc0 hty hb]; exact hmk'
          · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.pi hmk' hls.img hok' hgr' hls.vok)
              hls.vacc hgr'
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          simp only [StoreCells2, HotCellsApp2, HotCells, LnCells] at hm
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_binE {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b ty' : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.binE ty b ty' ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hcE, hty, h12, hdty, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs hls.grow.keep
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, binR_split _ h48 hd64]
  xnormt
  have hbody : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b ∧ (x.st.decodeE b).isSome ∧
      hOf t + 2 < ls.img.us.length := by
    rcases hview with hv | hv
    · have hv' := hls.ext.viewE? hv
      obtain ⟨-, ⟨-, hfo⟩, -, -⟩ := node_words hls.img hv'
      exact ⟨hfo, (kids_lam hwf hv).2, binR2_u2 hls.img hv'⟩
    · have hv' := hls.ext.viewE? hv
      obtain ⟨-, ⟨-, hfo⟩, -, -⟩ := node_words hls.img hv'
      exact ⟨hfo, (kids_forallE hwf hv).2, binR2_u2 hls.img hv'⟩
  obtain ⟨hfo, kb, hj0⟩ := hbody
  have kb' := isSome_ext hls.ext kb
  have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by rw [hbx]; exact hj0
  have hb32 := binR_lt32 hwf kb
  have hjb : b < ls.img.us.length := by
    have := (kid_facts2 hls.img kb').2.1; lia
  obtain ⟨vb, hvb⟩ := view_of_isSome kb'
  have hlbr := range_half hls.img hvb
  have hl16 : ls.st.lbr b < 2 ^ 16 := by
    rw [← hlbr]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  have hjb2 : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < ls.img.us.length := by rw [binR2_kid hbx hfo hb32]; exact hjb
  have hrb0 : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b :=
    binR2_kid hbx hfo hb32
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16)))).toNat =
      ls.st.lbr b := by
    rw [hrb0, binR2_lbr]; exact hlbr
  as_aux_lemma =>
    have E := fun (_ : Unit) => (⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hview, hcE, hty, h12⟩, ⟨hdty, hls, hacc', hwf, ht, hq, hal0, hfo, kb⟩, ⟨hj0, kb', hb32, hvb, hlbr, hl16, hrb0, hlbrv⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hsp h13 h14 h15 hdf hkept hal hlim1 hdd hlim hr13 ham hh32 hc0 hhd hcut hacc hwA hnw hstk hiok hbx hbp hview hcE hty h12 hdty hls hacc' hwf ht hq hal0 hfo kb hj0 kb' hb32 hvb hlbr hl16 hrb0 hlbrv
    xrun hk
    all_goals obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hview, hcE, hty, h12⟩, ⟨hdty, hls, hacc', hwf, ht, hq, hal0, hfo, kb⟩, ⟨hj0, kb', hb32, hvb, hlbr, hl16, hrb0, hlbrv⟩⟩ := E ()
    ·
      have hcT := edge_cut hl16 (edge_known hlbrv ‹_›)
      xcut (.binB ty b ty' ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, h12, ?_, ?_, Ext.refl _, hdty, hls⟩
        · rw [hrb0, hcE]; exact lwE_cut hcT
        · rw [hrb0]; exact hb32
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      refine Whole.wpS_callHeW (x := (⟨ls.st, ls.img, x.amount, ls.nst, x.pl, x.lim⟩ : LnEArgs)) (F := ?F) (by xtgt) (hc.edge h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ R
      case hd => lia
      case hmem =>
        simp only [lnGoEC, StoreCells2, HotCellsApp2, HotCells, LnCells, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [lnGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, by rw [hrb0]; exact hb32, by rw [hrb0]; exact kb', hnw, hls.memo.self,
          by have := hc.room; lia, ?_, by have := hc.room; lia⟩
        intro _
        have hrm := hc.room
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hacc', by rw [h14]; exact hwA⟩
      case hstk => exact binR_stk hstk hq h48 hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (edge_way hw hls h14 h15 hsp h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec)
          (by unfold Five; rw [ht, ← h14]; xnormt; xent)
          (let hb := bin_kids hwf hview; left_bin_at hwf hview hb.1 hb.2.1 hb.2.2.1 hty))))
      case hret =>
        intro s' _
        simp only [lnGoEC]
        refine binR_openE fun nst' => binR_pure fun hφ => ?_
        obtain ⟨hrax, hstable, hmemo'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrax hstable
        rw [hrb0] at hstable
        have hOK := LS.OK.after_edge hls hmemo'
        have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = b := by
          rw [hrax]
          have h := hrb0
          simp only [BitVec.toNat_setWidth] at h ⊢
          lia
        simp only [LnCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.binB ty b ty' ls.st ⟨ls.st, ls.img, ls.vi, nst'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, h12, ?_, ?_, Ext.refl _, hdty, hOK⟩
          · rw [hrdi, hcE]; exact lwE_edge (fun _ => hstable)
          · rw [hrdi]; exact hb32
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_binT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.binT ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, hrdi32, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs hls.grow.keep
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, binR_split _ h48 hd64]
  xnormt
  obtain ⟨-, hfo, hj0, -, -⟩ := binR2_kids hls.img (hview.imp hls.ext.viewE? hls.ext.viewE?)
  obtain ⟨-, -, -, kt, kb⟩ := binR2_kids hiok hview
  obtain ⟨-, -, hdty⟩ := lwE_grows' hwf kt hty
  have kb' := isSome_ext hls.ext kb
  have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by rw [hbx]; exact hj0
  clear hj0
  have hty32 := binR_lt32 hwf kt
  have hb32 := binR_lt32 hwf kb
  have hjb : b < ls.img.us.length := by
    have := (kid_facts2 hls.img kb').2.1; lia
  obtain ⟨vb, hvb⟩ := view_of_isSome kb'
  have hlbr := range_half hls.img hvb
  have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
    have h0 : cOf t < 65535 := hc0
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  have hrb : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b := binR2_kid hbx hfo hb32
  rw [← hrb] at hjb
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16)))).toNat =
      ls.st.lbr b := by
    rw [hrb, binR2_lbr]; exact hlbr
  as_aux_lemma =>
    have E := fun (_ : Unit) => (⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hview, hty, hrdi32, hls⟩, ⟨hacc', hwf, ht, hq, hal0, hfo, kt, kb, hdty⟩, ⟨kb', hty32, hb32, hvb, hlbr, hrsi, hrb, hlbrv⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hsp h13 h14 h15 hdf hkept hal hlim1 hdd hlim hr13 ham hh32 hc0 hhd hcut hacc hwA hnw hstk hiok hbx hbp hview hty hrdi32 hls hacc' hwf ht hq hal0 hfo kt kb hdty kb' hty32 hb32 hvb hlbr hrsi hrb hlbrv
    xrun hk
    all_goals obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hbx, hbp, hview, hty, hrdi32, hls⟩, ⟨hacc', hwf, ht, hq, hal0, hfo, kt, kb, hdty⟩, ⟨kb', hty32, hb32, hvb, hlbr, hrsi, hrb, hlbrv⟩⟩ := E ()
    ·
      have hcE := edge_depth hbp hc0 ‹_›
      xcut (.binE ty b s.regs.rdi.toBitVec.toNat ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hcE, hty, ?_, hdty, hls⟩
        simp only [BitVec.toNat_setWidth]; lia
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      have hc1 := binR_c1 hbp hc0 ‹_›
      have hle : ls.st.lbr b ≤ cOf t + 1 := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut ls.st b (cOf t + 1) = true := by rw [cut_iff hc1]; exact decide_eq_true hle
      xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrb]; exact lwE_cut hcT
        · rw [hrb]; exact hb32
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      have hc1 := binR_c1 hbp hc0 ‹_›
      have hlt : cOf t + 1 < ls.st.lbr b := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut ls.st b (cOf t + 1) = false := by
        rw [cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine Whole.wpS_callHeW (x := (LnArgs.sub x ls)) (F := ?F) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [lnGoC, LnArgs.sub, StoreCells2, HotCellsApp2, HotCells, LnCells, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
          by rw [hrsi]; exact hc1, by rw [hrb, hrsi]; exact hcF, hnw, hls.memo.self, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hacc', ?_, by rw [h14]; exact hwA⟩
        rw [h14]; exact hls.vacc
      case hstk => exact binR_stk hstk hq h48 hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (kid_way hw hls h14 h15 hsp h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec)
          (by unfold Five; rw [ht]; xnormt; xent)
          (fun _ hl => by dsimp only at hl; rw [hrb, hrsi] at hl; have hb := bin_kids hwf hview; exact left_bin2 hwf hview hb.1 hb.2.1 hc0 kt hty hcF kb' hl))))
      case hret =>
        intro s' _
        simp only [lnGoC]
        refine binR_openE fun st' => binR_openE fun img' => binR_openE fun vi' => binR_openE fun nst' =>
          binR_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo'⟩ := hφ
        simp only [LnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hmemo' hgr'
        rw [hrb, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls kb' hrun hok' hvok' hvacc' hgr' hmemo'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LnArgs.sub, LnCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', nst'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty,
            hOK⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.bin ty b) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hdi, hsi, hbx0, hbp0, h120, hview⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hacc
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hq : s.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [← h14, ← h15, ht, binR_split16 _ h48 hd64]
  xnormt
  obtain ⟨hfo, -, hw2, kt, kb⟩ := binR2_kids hiok hview
  have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
    rw [hdi]; exact Nat.lt_of_succ_lt hw2
  have hty32 := binR_lt32 hwf kt
  have hb32 := binR_lt32 hwf kb
  have hjt : ty < x.img.us.length := by
    have := (kid_facts2 hiok kt).2.1; lia
  obtain ⟨vt, hvt⟩ := view_of_isSome kt
  have hlbr := range_half hiok hvt
  have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrt : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty := binR2_kid hdiN hfo hty32
  rw [← hrt] at hjt
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16)))).toNat =
      x.st.lbr ty := by
    rw [hrt, binR2_lbr]; exact hlbr
  clear hw2
  as_aux_lemma =>
    have E := fun (_ : Unit) => (⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hdi, hsi, hbx0, hbp0, h120, hview⟩, ⟨hacc', hwf, ht, hq, hal0, e40, hfo, kt, kb⟩, ⟨hty32, hb32, hvt, hlbr, hsiN, hdiN, hsp40, hE, hrt⟩, hlbrv⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_))
    clear hsp h13 h14 h15 hdf hkept hal hlim1 hdd hlim hr13 ham hh32 hc0 hhd hcut hacc hwA hnw hstk hiok hdi hsi hbx0 hbp0 h120 hview hacc' hwf ht hq hal0 e40 hfo kt kb hty32 hb32 hvt hlbr hsiN hdiN hsp40 hE hrt hlbrv
    xrun hk
    all_goals obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd⟩, ⟨hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA⟩, ⟨hnw, hstk, hiok, hdi, hsi, hbx0, hbp0, h120, hview⟩, ⟨hacc', hwf, ht, hq, hal0, e40, hfo, kt, kb⟩, ⟨hty32, hb32, hvt, hlbr, hsiN, hdiN, hsp40, hE, hrt⟩, hlbrv⟩ := E ()
    ·
      have hle : x.st.lbr ty ≤ cOf t := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hsiN] at h
        exact h
      have hcT : lbrCut x.st ty (cOf t) = true := by rw [cut_iff hc0]; exact decide_eq_true hle
      xcut (.binT ty b (LS.ofArgs x))
      · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, hview, ?_, ?_, hE⟩
        · rw [hrt]; exact lwE_cut hcT
        · rw [hrt]; exact hty32
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [ht, binR_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
        xnormt
        xsep hm
    ·
      have hlt : cOf t < x.st.lbr ty := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hsiN] at h
        exact h
      have hcF : lbrCut x.st ty (cOf t) = false := by
        rw [cut_iff hc0]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine Whole.wpS_callHeW (x := (LnArgs.sub x (LS.ofArgs x))) (F := ?F) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F =>
        exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
      case hd => lia
      case hmem =>
        simp only [lnGoC, LnArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, LnCells, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hE.img, hE.vok, by rw [h13]; exact hr13, ham, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
          by rw [hsiN]; exact hc0, by rw [hrt, hsiN]; exact hcF, hnw, hE.memo.self, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hacc', ?_, by rw [h14]; exact hwA⟩
        rw [h14]; exact hE.vacc
      case hstk => exact binR_stk hstk hq h48 hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (kid_way hw hE h14 h15 hsp40 h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := s.regs.rbx.toBitVec) (d := s.regs.rbp.toBitVec) (e := s.regs.r12.toBitVec)
          (by unfold Five; rw [ht]; xnormt; xent)
          (fun _ hl => by dsimp only [LS.ofArgs] at hl; rw [hrt, hsiN] at hl; have hb := bin_kids hwf hview; exact left_bin1 hview hb.1 hb.2.1 hcF kt hl))))
      case hret =>
        intro s' _
        simp only [lnGoC]
        refine binR_openE fun st' => binR_openE fun img' => binR_openE fun vi' => binR_openE fun nst' =>
          binR_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo'⟩ := hφ
        simp only [LnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hmemo' hgr'
        rw [hrt, hsiN] at hrun
        replace hrun : lw x.amount ty (cOf t) x.st = _ := hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE kt hrun hok' hvok' hvacc' hgr' hmemo'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LnArgs.sub, LS.ofArgs, LnCells, StoreCells2, HotCellsApp2, HotCells, callEntry,
          Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.binT ty b ⟨st', img', vi', nst'⟩)
        · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, hview, ?_, ?_, hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.Walk.Ln
