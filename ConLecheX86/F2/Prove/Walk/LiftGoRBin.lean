import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.Prove.Walk.LiftGoRBin
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

omit [XHost] in
/-- The tag byte of a header unit (`cmpb $6, 0(%r15,%rbx,4)`): bits 0..7 of the zero-extended unit. -/
theorem binR2_tag (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  rw [fld_hdrAt_tag]; simp [BitVec.toNat_setWidth]

omit [XHost] in
/-- A child of a 12-byte node read as one unit (`movl 4(%r15,%rbx,4)` / `movl 8(%r15,%rbx,4)`), zero-extended. -/
theorem binR2_kid {us : List (BitVec 32)} {r : BitVec 64} {h j a : Nat} (hr : r.toNat = h)
    (hf : us.getD (h + j) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = a := by
  rw [hr, BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The range field of a header unit (`movzwl 2(%r15,%rdi,4), %eax`), zero-extended. -/
theorem binR2_lbr (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16)))).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 := by
  have h32 : (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16))).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 := by
    simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    show (us.getD j 0#32).toNat / 2 ^ 16 % 2 ^ 16 % 2 ^ 32 = (us.getD j 0#32).toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ 16
    have := (us.getD j 0#32).isLt
    omega
  rw [BitVec.toNat_setWidth, h32]
  have : ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 < 2 ^ 16 := by
    unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
/-- Unit `h + 2` of a viewed 12-byte node lies inside the arena image (the node is units `h`, `h + 1`, `h + 2`). -/
theorem binR2_u2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hw : (Node.e v).units = 3 := by rfl) : h + 2 < img.us.length := by
  obtain ⟨-, -, hs, -⟩ := node_words hok hv
  rw [hw] at hs
  simp only [Handle] at hs ⊢
  omega

set_option maxHeartbeats 4000000 in
theorem r_binB {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.binB ty b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, h12, hb, hrdi32, hext, hdty, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have hmk : mk ≤ dd - 48 := by omega
  have hty32 : ty' < 2 ^ 32 := binR_lt32 hls.img.wf hdty
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; bv_omega
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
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
      rw [hbx, hls.grow.len]; omega
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 6#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [binR2_tag, hbx]
      simp only [hdrAt]
      rw [hls.grow.old _ (by rw [hiok.top]; exact binR_top hwf hv)]
      rw [← hdrAt, hhdr.tag]; rfl
    as_aux_lemma =>
      xrun hk
      xcallHe (hc.lam.mono_room (d' := dd - 48) hmk (by omega)) with
        (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ LiftCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws ∗ R
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, LiftCells]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · simp only [BitVec.toNat_setWidth]; omega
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
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
          · rw [lw_lam_run hv hty_lt hb_lt hc0 hty hb]; exact hmk'
          · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.lam hmk' hls.img hok' hgr' hls.vok)
              hls.vacc hgr'
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells] at hm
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
      rw [hbx, hls.grow.len]; omega
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [binR2_tag, hbx]
      simp only [hdrAt]
      rw [hls.grow.old _ (by rw [hiok.top]; exact binR_top hwf hv)]
      rw [← hdrAt, hhdr.tag]; rfl
    have hX6 : (BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 6#8) = false := by
      rw [hX]; decide
    as_aux_lemma =>
      xrun hk
      xcallHe (hc.pi.mono_room (d' := dd - 48) hmk (by omega)) with
        (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ LiftCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws ∗ R
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, LiftCells]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · simp only [BitVec.toNat_setWidth]; omega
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
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
          · rw [lw_forallE_run hv hty_lt hb_lt hc0 hty hb]; exact hmk'
          · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.pi hmk' hls.img hok' hgr' hls.vok)
              hls.vacc hgr'
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells] at hm
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `lift_go__bin_e`**: the body at the depth `satLbr`. A body whose stored range is known is taken as it is; else
`lift_go_e` is asked at the reservation `dd - 48` and answers the body itself; then the cut `lift_go__bin_b`. -/
theorem r_binE {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b ty' : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.binE ty b ty' ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hcE, hty, h12, hdty, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; bv_omega
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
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
    have := (kid_facts2 hls.img kb').2.1; omega
  obtain ⟨vb, hvb⟩ := view_of_isSome kb'
  have hlbr := range_half hls.img hvb
  have hl16 : ls.st.lbr b < 2 ^ 16 := by
    rw [← hlbr]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  have hrb0 : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b :=
    binR2_kid hbx hfo hb32
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16)))).toNat =
      ls.st.lbr b := by
    rw [hrb0, binR2_lbr]; exact hlbr
  as_aux_lemma =>
    xrun hk
    ·
      have hcT := edge_cut hl16 (edge_known hlbrv ‹_›)
      xcut (.binB ty b ty' ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, h12, ?_, ?_, Ext.refl _, hdty, hls⟩
        · rw [hrb0, hcE]; exact lwE_cut hcT
        · rw [hrb0]; exact hb32
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      xcallHe (hc.edge h48) with (⟨ls.st, ls.img, x.amount, ls.ws, x.wbase, x.gen, x.lim⟩ : LiftEArgs) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ R
      case hd => omega
      case hmem =>
        simp only [liftGoEC, StoreCells2, HotCellsApp2, HotCells, LiftCells, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [liftGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, by rw [hrb0]; exact hb32, by rw [hrb0]; exact kb', hls.len, hnw, hls.memo, hls.stamps,
          by omega, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; bv_omega
        rw [e]
        omega
      case hacc =>
        simp only [liftGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hacc', hwA⟩
      case hstk => exact binR_stk hstk hq h48 hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        simp only [liftGoEC]
        refine binR_openE fun ws' => binR_pure fun hφ => ?_
        obtain ⟨hrax, hstable, hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrax hstable
        rw [hrb0] at hstable
        have hOK := LS.OK.after_edge hls hlen' hmemo' hst' hlive'
        have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = b := by
          rw [hrax]
          have h := hrb0
          simp only [BitVec.toNat_setWidth] at h ⊢
          omega
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.binB ty b ty' ls.st ⟨ls.st, ls.img, ls.vi, ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, h12, ?_, ?_, Ext.refl _, hdty, hOK⟩
          · rw [hrdi, hcE]; exact lwE_edge (fun _ => hstable)
          · rw [hrdi]; exact hb32
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_binT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.binT ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, hrdi32, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; bv_omega
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, binR_split _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, ⟨-, hfo⟩, -, -⟩ := node_words hls.img hv'
    replace hfo : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    obtain ⟨-, -, hdty⟩ := lwE_grows' hwf kt hty
    have kb' := isSome_ext hls.ext kb
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by
      rw [hbx]; exact binR2_u2 hls.img hv'
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjb : b < ls.img.us.length := by
      have := (kid_facts2 hls.img kb').2.1; omega
    obtain ⟨vb, hvb⟩ := view_of_isSome kb'
    have hlbr := range_half hls.img hvb
    have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
      have h0 : cOf t < 65535 := hc0
      rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; omega
    as_aux_lemma =>
      xrun hk
      ·
        have hcE := edge_depth hbp hc0 ‹_›
        xcut (.binE ty b s.regs.rdi.toBitVec.toNat ls)
        · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inl hv, hcE, hty, ?_, hdty, hls⟩
          simp only [BitVec.toNat_setWidth]; omega
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm
      · have hc1 := binR_c1 hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg]; exact binR2_kid hbx hfo hb32
        rw [← hrb] at hjb
        have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD rb.toNat 0#32 >>>
            16)))).toNat = ls.st.lbr b := by
          rw [binR2_lbr, hrb]; exact hlbr
        xrun hk
        ·
          have hle : ls.st.lbr b ≤ cOf t + 1 := by
            have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = false›
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
            rw [hlbrv, hrsi] at h
            exact h
          have hcT : lbrCut ls.st b (cOf t + 1) = true := by rw [cut_iff hc1]; exact decide_eq_true hle
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inl hv, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · rw [hrb]; exact lwE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
            xnormt
            xsep hm
        ·
          have hlt : cOf t + 1 < ls.st.lbr b := by
            have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = true›
            simp only [BitVec.ult, decide_eq_true_eq] at h
            rw [hlbrv, hrsi] at h
            exact h
          have hcF : lbrCut ls.st b (cOf t + 1) = false := by
            rw [cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
          xcallHe (hc.go h48) with (LiftArgs.sub x ls) (frame := F)
          case F =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => omega
          case hmem =>
            simp only [liftGoC, LiftArgs.sub, StoreCells2, HotCellsApp2, HotCells, LiftCells, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
              by rw [hrsi]; exact hc1, by rw [hrb, hrsi]; exact hcF, hls.len, hnw, hls.memo, hls.stamps, hlim, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; bv_omega
            rw [e]
            omega
          case hacc =>
            simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA⟩
            rw [h14]; exact hls.vacc
          case hstk => exact binR_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
          case hret =>
            intro s' _
            simp only [liftGoC]
            refine binR_openE fun st' => binR_openE fun img' => binR_openE fun vi' => binR_openE fun ws' =>
              binR_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
            simp only [LiftArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb, hrsi] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [LiftArgs.sub, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
              Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
                hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inl hv, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty,
                hOK⟩
              · simp only [BitVec.toNat_setWidth]; omega
              · rw [lwE_go hcF, hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              · simp only [BitVec.toNat_setWidth]; omega
            · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm
  ·
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, ⟨-, hfo⟩, -, -⟩ := node_words hls.img hv'
    replace hfo : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    obtain ⟨-, -, hdty⟩ := lwE_grows' hwf kt hty
    have kb' := isSome_ext hls.ext kb
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by
      rw [hbx]; exact binR2_u2 hls.img hv'
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjb : b < ls.img.us.length := by
      have := (kid_facts2 hls.img kb').2.1; omega
    obtain ⟨vb, hvb⟩ := view_of_isSome kb'
    have hlbr := range_half hls.img hvb
    have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
      have h0 : cOf t < 65535 := hc0
      rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; omega
    as_aux_lemma =>
      xrun hk
      ·
        have hcE := edge_depth hbp hc0 ‹_›
        xcut (.binE ty b s.regs.rdi.toBitVec.toNat ls)
        · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inr hv, hcE, hty, ?_, hdty, hls⟩
          simp only [BitVec.toNat_setWidth]; omega
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm
      · have hc1 := binR_c1 hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg]; exact binR2_kid hbx hfo hb32
        rw [← hrb] at hjb
        have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD rb.toNat 0#32 >>>
            16)))).toNat = ls.st.lbr b := by
          rw [binR2_lbr, hrb]; exact hlbr
        xrun hk
        ·
          have hle : ls.st.lbr b ≤ cOf t + 1 := by
            have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = false›
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
            rw [hlbrv, hrsi] at h
            exact h
          have hcT : lbrCut ls.st b (cOf t + 1) = true := by rw [cut_iff hc1]; exact decide_eq_true hle
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inr hv, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · rw [hrb]; exact lwE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
            xnormt
            xsep hm
        ·
          have hlt : cOf t + 1 < ls.st.lbr b := by
            have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = true›
            simp only [BitVec.ult, decide_eq_true_eq] at h
            rw [hlbrv, hrsi] at h
            exact h
          have hcF : lbrCut ls.st b (cOf t + 1) = false := by
            rw [cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
          xcallHe (hc.go h48) with (LiftArgs.sub x ls) (frame := F)
          case F =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => omega
          case hmem =>
            simp only [liftGoC, LiftArgs.sub, StoreCells2, HotCellsApp2, HotCells, LiftCells, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
              by rw [hrsi]; exact hc1, by rw [hrb, hrsi]; exact hcF, hls.len, hnw, hls.memo, hls.stamps, hlim, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; bv_omega
            rw [e]
            omega
          case hacc =>
            simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA⟩
            rw [h14]; exact hls.vacc
          case hstk => exact binR_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
          case hret =>
            intro s' _
            simp only [liftGoC]
            refine binR_openE fun st' => binR_openE fun img' => binR_openE fun vi' => binR_openE fun ws' =>
              binR_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
            simp only [LiftArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb, hrsi] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [LiftArgs.sub, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
              Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
                hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inr hv, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty,
                hOK⟩
              · simp only [BitVec.toNat_setWidth]; omega
              · rw [lwE_go hcF, hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              · simp only [BitVec.toNat_setWidth]; omega
            · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.bin ty b) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hdi, hsi, hbx0, hbp0, h120, hview⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hacc
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 40#64 := by rw [hsp]; bv_omega
  have hq : s.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [hsp]; bv_omega
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by omega)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; bv_omega
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [← h14, ← h15, ht, binR_split16 _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨-, ⟨hfo, -⟩, -, -⟩ := node_words hiok hv
    replace hfo : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty := hfo
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
      have := binR2_u2 hiok hv; rw [hdi]; show hOf t + 1 < _; omega
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjt : ty < x.img.us.length := by
      have := (kid_facts2 hiok kt).2.1; omega
    obtain ⟨vt, hvt⟩ := view_of_isSome kt
    have hlbr := range_half hiok hvt
    have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
    have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
    have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; bv_omega
    as_aux_lemma =>
      xrun hk
      generalize hg : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = rt
      have hrt : rt.toNat = ty := by rw [← hg]; exact binR2_kid hdiN hfo hty32
      rw [← hrt] at hjt
      have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD rt.toNat 0#32 >>>
          16)))).toNat = x.st.lbr ty := by
        rw [binR2_lbr, hrt]; exact hlbr
      xrun hk
      ·
        have hle : x.st.lbr ty ≤ cOf t := by
          have h := ‹s.regs.rsi.toBitVec.ult _ = false›
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
          rw [hlbrv, hsiN] at h
          exact h
        have hcT : lbrCut x.st ty (cOf t) = true := by rw [cut_iff hc0]; exact decide_eq_true hle
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inl hv, ?_, ?_, hE⟩
          · rw [hrt]; exact lwE_cut hcT
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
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
        xcallHe (hc.go h48) with (LiftArgs.sub x (LS.ofArgs x)) (frame := F)
        case F =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
        case hd => omega
        case hmem =>
          simp only [liftGoC, LiftArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, LiftCells, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hE.img, hE.vok, by rw [h13]; exact hr13, ham, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
            by rw [hsiN]; exact hc0, by rw [hrt, hsiN]; exact hcF, hE.len, hnw, hE.memo, hE.stamps, hlim, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [hsp]; bv_omega
          rw [e]
          omega
        case hacc =>
          simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hacc', ?_, hwA⟩
          rw [h14]; exact hE.vacc
        case hstk => exact binR_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hret =>
          intro s' _
          simp only [liftGoC]
          refine binR_openE fun st' => binR_openE fun img' => binR_openE fun vi' => binR_openE fun ws' =>
            binR_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
          simp only [LiftArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
          rw [hrt, hsiN] at hrun
          replace hrun : lw x.amount ty (cOf t) x.st = _ := hrun
          rw [h14] at hvacc'
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [LiftArgs.sub, LS.ofArgs, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry,
            Reg64s.get64, Reg64s.set64]
          xrun hk
          xcut (.binT ty b ⟨st', img', vi', ws'⟩)
          · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inl hv, ?_, ?_, hOK⟩
            · rw [lwE_go hcF, hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            · simp only [BitVec.toNat_setWidth]; omega
          · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
            xnormt
            xsep hm
  ·
    obtain ⟨-, ⟨hfo, -⟩, -, -⟩ := node_words hiok hv
    replace hfo : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty := hfo
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
      have := binR2_u2 hiok hv; rw [hdi]; show hOf t + 1 < _; omega
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjt : ty < x.img.us.length := by
      have := (kid_facts2 hiok kt).2.1; omega
    obtain ⟨vt, hvt⟩ := view_of_isSome kt
    have hlbr := range_half hiok hvt
    have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
    have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
    have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; bv_omega
    as_aux_lemma =>
      xrun hk
      generalize hg : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = rt
      have hrt : rt.toNat = ty := by rw [← hg]; exact binR2_kid hdiN hfo hty32
      rw [← hrt] at hjt
      have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD rt.toNat 0#32 >>>
          16)))).toNat = x.st.lbr ty := by
        rw [binR2_lbr, hrt]; exact hlbr
      xrun hk
      ·
        have hle : x.st.lbr ty ≤ cOf t := by
          have h := ‹s.regs.rsi.toBitVec.ult _ = false›
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
          rw [hlbrv, hsiN] at h
          exact h
        have hcT : lbrCut x.st ty (cOf t) = true := by rw [cut_iff hc0]; exact decide_eq_true hle
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inr hv, ?_, ?_, hE⟩
          · rw [hrt]; exact lwE_cut hcT
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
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
        xcallHe (hc.go h48) with (LiftArgs.sub x (LS.ofArgs x)) (frame := F)
        case F =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
        case hd => omega
        case hmem =>
          simp only [liftGoC, LiftArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, LiftCells, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hE.img, hE.vok, by rw [h13]; exact hr13, ham, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
            by rw [hsiN]; exact hc0, by rw [hrt, hsiN]; exact hcF, hE.len, hnw, hE.memo, hE.stamps, hlim, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [hsp]; bv_omega
          rw [e]
          omega
        case hacc =>
          simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hacc', ?_, hwA⟩
          rw [h14]; exact hE.vacc
        case hstk => exact binR_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hret =>
          intro s' _
          simp only [liftGoC]
          refine binR_openE fun st' => binR_openE fun img' => binR_openE fun vi' => binR_openE fun ws' =>
            binR_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
          simp only [LiftArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
          rw [hrt, hsiN] at hrun
          replace hrun : lw x.amount ty (cOf t) x.st = _ := hrun
          rw [h14] at hvacc'
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [LiftArgs.sub, LS.ofArgs, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry,
            Reg64s.get64, Reg64s.set64]
          xrun hk
          xcut (.binT ty b ⟨st', img', vi', ws'⟩)
          · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inr hv, ?_, ?_, hOK⟩
            · rw [lwE_go hcF, hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            · simp only [BitVec.toNat_setWidth]; omega
          · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
            xnormt
            xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGo
