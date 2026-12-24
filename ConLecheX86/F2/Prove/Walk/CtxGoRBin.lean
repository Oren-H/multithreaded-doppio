import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.Prove.Walk.AbsGoRBin
import ConLecheX86.F2.Prove.Walk.CtxGoStep
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

omit [XHost] in
/-- Units `h + 1`, `h + 2` of a viewed node of three units (lam, pi) lie inside the arena image. -/
theorem rbin_w1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hw : (Node.e v).units = 3 := by rfl) : h + 2 < img.us.length := by
  obtain ⟨-, -, hlen, -⟩ := node_words hok hv
  rw [hw] at hlen
  simp only [Handle] at hlen ⊢
  lia

omit [XHost] in
/-- The low byte of a unit (`cmpb $T, 0(%r15,%rbx,4)`) is the header's tag field. -/
theorem rbin_tag8 (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  have := (us.getD j 0).isLt
  lia

omit [XHost] in
/-- **The text's cutoff test is the model's**: the F_FVAR bit clear iff `fvCut`. -/
theorem rbin_cut_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (img.us.getD h 0#32 &&& 256#32 = 0#32) ↔ fvCut st h = true := by
  have e : BitVec.setWidth 32 (BitVec.setWidth 64 (img.us.getD h 0#32)) = img.us.getD h 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := (img.us.getD h 0#32).isLt; lia
  have hbit := rbin_bit (BitVec.setWidth 64 (img.us.getD h 0#32))
  rw [e] at hbit
  rw [hbit, cut_fv]
  have hfv : (ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 = 1) =
      (st.hasFV h = true) := fv_bit hok hv
  have hlt : ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 < 2 := by
    unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  cases hb : st.hasFV h
  · rw [hb] at hfv
    have : ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 ≠ 1 :=
      fun e => by rw [e] at hfv; simp at hfv
    simp only [Bool.not_false, iff_true]
    lia
  · rw [hb] at hfv
    have : ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 = 1 := by rw [hfv]
    simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    lia

omit [XHost] in
/-- The `je` not taken (the F_FVAR bit set): the child is walked. -/
theorem rbin_cutF {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hne : (img.us.getD h 0#32 &&& 256#32 == 0#32) = false) :
    fvCut st h = false := by
  have h' : ¬ (img.us.getD h 0#32 &&& 256#32 = 0#32) := by
    intro he; rw [he] at hne; exact absurd hne (by decide)
  rw [rbin_cut_iff hok hv] at h'
  cases hc : fvCut st h
  · rfl
  · exact absurd hc h'

omit [XHost] in
/-- A unit that holds the child `a` and equals the low half of a register holding `a'`: `a' = a`. -/
theorem rbin_unit_eq {us : List (BitVec 32)} {j a a' : Nat} {r : BitVec 64} (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) (hr : r.toNat = a') (ha' : a' < 2 ^ 32) (he : us.getD j 0#32 = BitVec.setWidth 32 r) :
    a' = a := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf] at he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth] at this
  lia

set_option maxHeartbeats 4000000 in
theorem r_binB {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.binB ty b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc, hwA,
    hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hc1, hty, h12, hb, hrdi32, hext, hdty, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs hls.grow.keep
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by lia
  have hmk : mk ≤ dd - 48 := by lia
  have hty32 : ty' < 2 ^ 32 := rbin_lt32 hls.img.wf hdty
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, rbin_split _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨⟨res, hhdr⟩, -, -, -⟩ := node_words hiok hv
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    obtain ⟨hwf1, hx1, -⟩ := clE_grows' hwf kt hty
    obtain ⟨-, -, hd2⟩ := clE_grows' hwf1 (isSome_ext hx1 kb) hb
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, hfo, -, -⟩ := node_words hls.img hv'
    replace hfo : ls.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
        ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by rw [hbx]; exact rbin_w1 hls.img hv'
    have hj0 : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by lia
    have hj1 : s.regs.rbx.toBitVec.toNat + 1 < ls.img.us.length := by lia
    have hty0 := rbin_lt32 hwf kt
    have hb0 := rbin_lt32 hwf kb
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 6#8 := by
      rw [hbx, show (0#32 : BitVec 32) = 0 from rfl,
        hls.grow.old _ (by rw [hiok.top]; exact rbin_top hwf hv)]
      apply BitVec.eq_of_toNat_eq
      rw [rbin_tag8, hhdr.tag]; rfl
    as_aux_lemma =>
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
      obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rbx.toBitVec hj0
      obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rbx.toBitVec 4 1 rfl hj1
      obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl hj
      xrun hk
      ·
        xcallHe (hc.lam.mono_room (d' := dd - 48) hmk (by lia)) with
          (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := Fr0)
        case Fr0 =>
          exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
            V.cells s.regs.r14.toBitVec ls.vi ∗ CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws x.low x.cw ls.pw ∗ R
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
            HotCellsApp2, HotCells, CxCells, LiftCells]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · simp only [BitVec.toNat_setWidth]; lia
        case hacc => exact hacc'
        case hstk => exact rbin_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
          refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            kept_trans hkept hk'⟩ hm' ?_))
          xaf
        case hret =>
          intro s' _
          simp only [ConLecheX86.F2.Prove.Store.binC]
          refine rbin_openE fun st' => rbin_openE fun img' => rbin_pure fun hφ => ?_
          obtain ⟨hmk', hok', hgr'⟩ := hφ
          xrun hk
          xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws, ls.pw⟩)
          · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
            · rw [cl_lam_run hv hty_lt hb_lt hc1 hty hb]; exact hmk'
            · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
            · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.lam hmk' hls.img hok' hgr' hls.vok)
                hls.vacc hgr'
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
            simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells] at hm
            xnormt
            xsep hm
      ·
        have e1 : ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.r12.toBitVec := by
          assumption
        have e2 : ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
          assumption
        rw [hbx] at e1 e2
        have hty_eq : ty' = ty := rbin_unit_eq hfo.1 hty0 h12 hty32 e1
        have hb_eq : s.regs.rdi.toBitVec.toNat = b := rbin_unit_eq hfo.2 hb0 rfl hrdi32 e2
        rw [hty_eq] at hty
        rw [hb_eq] at hb
        have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (hOf t, ls.st) :=
          cl_lam_same hv hty_lt hb_lt hc1 hty hb hls.img.wf hls.ext
        have hh32' : hOf t < 2 ^ 32 := hh32
        xcut (.out (hOf t) ls)
        · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hrun, ?_, hh32, hls⟩
          simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        xcallHe (hc.lam.mono_room (d' := dd - 48) hmk (by lia)) with
          (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := Fr0)
        case Fr0 =>
          exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
            V.cells s.regs.r14.toBitVec ls.vi ∗ CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws x.low x.cw ls.pw ∗ R
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
            HotCellsApp2, HotCells, CxCells, LiftCells]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · simp only [BitVec.toNat_setWidth]; lia
        case hacc => exact hacc'
        case hstk => exact rbin_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
          refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            kept_trans hkept hk'⟩ hm' ?_))
          xaf
        case hret =>
          intro s' _
          simp only [ConLecheX86.F2.Prove.Store.binC]
          refine rbin_openE fun st' => rbin_openE fun img' => rbin_pure fun hφ => ?_
          obtain ⟨hmk', hok', hgr'⟩ := hφ
          xrun hk
          xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws, ls.pw⟩)
          · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
            · rw [cl_lam_run hv hty_lt hb_lt hc1 hty hb]; exact hmk'
            · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
            · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.lam hmk' hls.img hok' hgr' hls.vok)
                hls.vacc hgr'
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
            simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells] at hm
            xnormt
            xsep hm
  ·
    obtain ⟨⟨res, hhdr⟩, -, -, -⟩ := node_words hiok hv
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    obtain ⟨hwf1, hx1, -⟩ := clE_grows' hwf kt hty
    obtain ⟨-, -, hd2⟩ := clE_grows' hwf1 (isSome_ext hx1 kb) hb
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, hfo, -, -⟩ := node_words hls.img hv'
    replace hfo : ls.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
        ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by rw [hbx]; exact rbin_w1 hls.img hv'
    have hj0 : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by lia
    have hj1 : s.regs.rbx.toBitVec.toNat + 1 < ls.img.us.length := by lia
    have hty0 := rbin_lt32 hwf kt
    have hb0 := rbin_lt32 hwf kb
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by
      rw [hbx, show (0#32 : BitVec 32) = 0 from rfl,
        hls.grow.old _ (by rw [hiok.top]; exact rbin_top hwf hv)]
      apply BitVec.eq_of_toNat_eq
      rw [rbin_tag8, hhdr.tag]; rfl
    have hX6 : (BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 6#8) = false := by
      rw [hX]; decide
    as_aux_lemma =>
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
      obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rbx.toBitVec hj0
      obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rbx.toBitVec 4 1 rfl hj1
      obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl hj
      xrun hk
      ·
        xcallHe (hc.pi.mono_room (d' := dd - 48) hmk (by lia)) with
          (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := Fr0)
        case Fr0 =>
          exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
            V.cells s.regs.r14.toBitVec ls.vi ∗ CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws x.low x.cw ls.pw ∗ R
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
            HotCellsApp2, HotCells, CxCells, LiftCells]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · simp only [BitVec.toNat_setWidth]; lia
        case hacc => exact hacc'
        case hstk => exact rbin_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
          refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            kept_trans hkept hk'⟩ hm' ?_))
          xaf
        case hret =>
          intro s' _
          simp only [ConLecheX86.F2.Prove.Store.binC]
          refine rbin_openE fun st' => rbin_openE fun img' => rbin_pure fun hφ => ?_
          obtain ⟨hmk', hok', hgr'⟩ := hφ
          xrun hk
          xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws, ls.pw⟩)
          · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
            · rw [cl_forallE_run hv hty_lt hb_lt hc1 hty hb]; exact hmk'
            · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
            · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.pi hmk' hls.img hok' hgr' hls.vok)
                hls.vacc hgr'
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
            simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells] at hm
            xnormt
            xsep hm
      ·
        have e1 : ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.r12.toBitVec := by
          assumption
        have e2 : ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
          assumption
        rw [hbx] at e1 e2
        have hty_eq : ty' = ty := rbin_unit_eq hfo.1 hty0 h12 hty32 e1
        have hb_eq : s.regs.rdi.toBitVec.toNat = b := rbin_unit_eq hfo.2 hb0 rfl hrdi32 e2
        rw [hty_eq] at hty
        rw [hb_eq] at hb
        have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (hOf t, ls.st) :=
          cl_forallE_same hv hty_lt hb_lt hc1 hty hb hls.img.wf hls.ext
        have hh32' : hOf t < 2 ^ 32 := hh32
        xcut (.out (hOf t) ls)
        · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hrun, ?_, hh32, hls⟩
          simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        xcallHe (hc.pi.mono_room (d' := dd - 48) hmk (by lia)) with
          (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := Fr0)
        case Fr0 =>
          exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
            V.cells s.regs.r14.toBitVec ls.vi ∗ CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws x.low x.cw ls.pw ∗ R
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
            HotCellsApp2, HotCells, CxCells, LiftCells]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hls.img, hdty, hd2, ?_, ?_⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · simp only [BitVec.toNat_setWidth]; lia
        case hacc => exact hacc'
        case hstk => exact rbin_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
          refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            kept_trans hkept hk'⟩ hm' ?_))
          xaf
        case hret =>
          intro s' _
          simp only [ConLecheX86.F2.Prove.Store.binC]
          refine rbin_openE fun st' => rbin_openE fun img' => rbin_pure fun hφ => ?_
          obtain ⟨hmk', hok', hgr'⟩ := hφ
          xrun hk
          xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws, ls.pw⟩)
          · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, ?_, rfl, ?_, ?_⟩
            · rw [cl_forallE_run hv hty_lt hb_lt hc1 hty hb]; exact hmk'
            · exact (handle_bounds hok'.wf (internE_node hls.img.wf hmk')).2
            · exact LS.OK.after_mk hls (internE_ext hls.img.wf hmk') hok' (hc.keep.pi hmk' hls.img hok' hgr' hls.vok)
                hls.vacc hgr'
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
            simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells] at hm
            xnormt
            xsep hm

set_option maxHeartbeats 4000000 in
theorem r_binT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.binT ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc, hwA,
    hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hview, hty, hrdi32, hls⟩ := hpre
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs hls.grow.keep
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, rbin_split _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, hfo, -, -⟩ := node_words hls.img hv'
    replace hfo : ls.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
        ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    obtain ⟨-, -, hdty⟩ := clE_grows' hwf kt hty
    have kb' := isSome_ext hls.ext kb
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by
      rw [hbx]; exact rbin_w1 hls.img hv'
    have hty32 := rbin_lt32 hwf kt
    have hb32 := rbin_lt32 hwf kb
    have hjb : b < ls.img.us.length := by have := kid_facts2 hls.img kb'; lia
    obtain ⟨vb, hvb⟩ := view_of_isSome kb'
    have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
      have h0 : cOf t < 2147483647 := hc0
      rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
    as_aux_lemma =>
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
      obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl hj
      xstep 8
      ·
        xend
        exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
      ·
        have hc1 := absLim_succ hbp hc0 ‹_›
        have hrb : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b := unit_val (by rw [hbx]; exact hfo.2) hb32
        have hlow : b < x.low.toNat := low_lt hrb ‹BitVec.ult _ x.low = true›
        xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
        · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inl hv, hc1, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · rw [hrb]; exact clE_old hk32.2.low hlow
          · rw [hrb]; exact hb32
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm
      · have hc1 := absLim_succ hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg]; exact unit_val (by rw [hbx]; exact hfo.2) hb32
        rw [← hrb] at hjb
        obtain ⟨rd0, ra0⟩ := hU.unit0 rb hjb
        xrun hk
        ·
          have hcT : fvCut ls.st b = true := by
            have h := ‹ls.img.us.getD _ 0#32 &&& 256#32 = 0#32›
            rw [hrb] at h
            exact (rbin_cut_iff hls.img hvb).1 h
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inl hv, hc1, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; lia
            · rw [hrb]; exact clE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
            xnormt
            xsep hm
        ·
          have hcF : fvCut ls.st b = false := by
            have h := ‹(ls.img.us.getD _ 0#32 &&& 256#32 == 0#32) = false›
            rw [hrb] at h
            exact rbin_cutF hls.img hvb h
          xcallHe (hc.go h48) with (CtxArgs.sub x ls) (frame := Fr0)
          case Fr0 =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => lia
          case hmem =>
            simp only [ctxGoC, CtxArgs.sub, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrb]; exact hk32.2.sub hls (hk32.2.view hv) (by simp [Node.kids]) (kids_lam hk32.2.bok.wf (hk32.2.view hv)).2 (by rw [hrsi]; exact Nat.le_refl _)⟩, by rw [hrb]; exact hb32,
              by rw [hrb]; exact kb', by rw [hrsi]; exact hc1, by rw [hrb]; exact hcF, hls.len, hnw, hls.memo,
              hls.stamps, hlim, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            rw [e]
            lia
          case hacc =>
            simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA⟩
            rw [h14]; exact hls.vacc
          case hstk => exact rbin_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
          case hret =>
            intro s' _
            simp only [ctxGoC]
            refine rbin_openE fun st' => rbin_openE fun img' => rbin_openE fun vi' => rbin_openE fun ws' => rbin_openE fun pw' =>
              rbin_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
            simp only [CtxArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb, hrsi] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [CtxArgs.sub, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
              Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws', pw'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
                hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inl hv, hc1, hty, ?_, ?_, ?_, hX,
                isSome_ext hX hdty, hOK⟩
              · simp only [BitVec.toNat_setWidth]; lia
              · rw [clE_go hcF hls.img.wf kb' hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
              · simp only [BitVec.toNat_setWidth]; lia
            · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm
  ·
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, hfo, -, -⟩ := node_words hls.img hv'
    replace hfo : ls.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
        ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    have hkid := kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    obtain ⟨-, -, hdty⟩ := clE_grows' hwf kt hty
    have kb' := isSome_ext hls.ext kb
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by
      rw [hbx]; exact rbin_w1 hls.img hv'
    have hty32 := rbin_lt32 hwf kt
    have hb32 := rbin_lt32 hwf kb
    have hjb : b < ls.img.us.length := by have := kid_facts2 hls.img kb'; lia
    obtain ⟨vb, hvb⟩ := view_of_isSome kb'
    have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
      have h0 : cOf t < 2147483647 := hc0
      rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
    as_aux_lemma =>
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
      obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl hj
      xstep 8
      ·
        xend
        exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
      ·
        have hc1 := absLim_succ hbp hc0 ‹_›
        have hrb : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b := unit_val (by rw [hbx]; exact hfo.2) hb32
        have hlow : b < x.low.toNat := low_lt hrb ‹BitVec.ult _ x.low = true›
        xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
        · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inr hv, hc1, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · rw [hrb]; exact clE_old hk32.2.low hlow
          · rw [hrb]; exact hb32
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
          xnormt
          xsep hm
      · have hc1 := absLim_succ hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg]; exact unit_val (by rw [hbx]; exact hfo.2) hb32
        rw [← hrb] at hjb
        obtain ⟨rd0, ra0⟩ := hU.unit0 rb hjb
        xrun hk
        ·
          have hcT : fvCut ls.st b = true := by
            have h := ‹ls.img.us.getD _ 0#32 &&& 256#32 = 0#32›
            rw [hrb] at h
            exact (rbin_cut_iff hls.img hvb).1 h
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inr hv, hc1, hty, ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; lia
            · rw [hrb]; exact clE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
            xnormt
            xsep hm
        ·
          have hcF : fvCut ls.st b = false := by
            have h := ‹(ls.img.us.getD _ 0#32 &&& 256#32 == 0#32) = false›
            rw [hrb] at h
            exact rbin_cutF hls.img hvb h
          xcallHe (hc.go h48) with (CtxArgs.sub x ls) (frame := Fr0)
          case Fr0 =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => lia
          case hmem =>
            simp only [ctxGoC, CtxArgs.sub, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrb]; exact hk32.2.sub hls (hk32.2.view hv) (by simp [Node.kids]) (kids_forallE hk32.2.bok.wf (hk32.2.view hv)).2 (by rw [hrsi]; exact Nat.le_refl _)⟩, by rw [hrb]; exact hb32,
              by rw [hrb]; exact kb', by rw [hrsi]; exact hc1, by rw [hrb]; exact hcF, hls.len, hnw, hls.memo,
              hls.stamps, hlim, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            rw [e]
            lia
          case hacc =>
            simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA⟩
            rw [h14]; exact hls.vacc
          case hstk => exact rbin_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
          case hret =>
            intro s' _
            simp only [ctxGoC]
            refine rbin_openE fun st' => rbin_openE fun img' => rbin_openE fun vi' => rbin_openE fun ws' => rbin_openE fun pw' =>
              rbin_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
            simp only [CtxArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb, hrsi] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [CtxArgs.sub, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
              Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws', pw'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
                hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, Or.inr hv, hc1, hty, ?_, ?_, ?_, hX,
                isSome_ext hX hdty, hOK⟩
              · simp only [BitVec.toNat_setWidth]; lia
              · rw [clE_go hcF hls.img.wf kb' hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
              · simp only [BitVec.toNat_setWidth]; lia
            · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, rbin_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.bin ty b) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc, hwA,
    hnw, hstk, hiok, hd64⟩, hdi, hsi, hbx0, hbp0, h120, hview⟩ := hpre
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
  simp only [Mem2, Pushed2, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [← h14, ← h15, ht, rbin_split16 _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨-, hfo, -, -⟩ := node_words hiok hv
    replace hfo : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
    have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
      have := rbin_w1 hiok hv; rw [hdiN]; lia
    have hty32 := rbin_lt32 hwf kt
    have hb32 := rbin_lt32 hwf kb
    have hjt : ty < x.img.us.length := by have := kid_facts2 hiok kt; lia
    obtain ⟨vt, hvt⟩ := view_of_isSome kt
    have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
    have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    as_aux_lemma =>
      xstep 6
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
      obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rdi.toBitVec 4 1 rfl hj
      xstep 3
      ·
        have hrt : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty := unit_val (by rw [hdiN]; exact hfo.1) hty32
        have hlow : ty < x.low.toNat := low_lt hrt ‹BitVec.ult _ x.low = true›
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inl hv, ?_, ?_, hE⟩
          · rw [hrt]; exact clE_old hk32.2.low hlow
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
          xnormt
          xsep hm
      generalize hg : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = rt
      have hrt : rt.toNat = ty := by rw [← hg]; exact unit_val (by rw [hdiN]; exact hfo.1) hty32
      rw [← hrt] at hjt
      obtain ⟨rd0, ra0⟩ := hU.unit0 rt hjt
      xrun hk
      ·
        have hcT : fvCut x.st ty = true := by
          have h := ‹x.img.us.getD _ 0#32 &&& 256#32 = 0#32›
          rw [hrt] at h
          exact (rbin_cut_iff hiok hvt).1 h
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inl hv, ?_, ?_, hE⟩
          · rw [hrt]; exact clE_cut hcT
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
          xnormt
          xsep hm
      ·
        have hcF : fvCut x.st ty = false := by
          have h := ‹(x.img.us.getD _ 0#32 &&& 256#32 == 0#32) = false›
          rw [hrt] at h
          exact rbin_cutF hiok hvt h
        xcallHe (hc.go h48) with (CtxArgs.sub x (LS.ofArgs x)) (frame := Fr0)
        case Fr0 =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
        case hd => lia
        case hmem =>
          simp only [ctxGoC, CtxArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hE.img, hE.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrt]; exact hk32.2.sub hE (hk32.2.view hv) (by simp [Node.kids]) (kids_lam hk32.2.bok.wf (hk32.2.view hv)).1 (by rw [hsiN]; exact Nat.le_succ _)⟩, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
            by rw [hsiN]; exact hc0, by rw [hrt]; exact hcF, hE.len, hnw, hE.memo, hE.stamps, hlim, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e]
          lia
        case hacc =>
          simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hacc', ?_, hwA⟩
          rw [h14]; exact hE.vacc
        case hstk => exact rbin_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hret =>
          intro s' _
          simp only [ctxGoC]
          refine rbin_openE fun st' => rbin_openE fun img' => rbin_openE fun vi' => rbin_openE fun ws' => rbin_openE fun pw' =>
            rbin_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
          simp only [CtxArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
          rw [hrt, hsiN] at hrun
          replace hrun : clGoF2 x.d x.vs ty (cOf t) x.st = _ := hrun
          rw [h14] at hvacc'
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [CtxArgs.sub, LS.ofArgs, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
            Reg64s.set64]
          xrun hk
          xcut (.binT ty b ⟨st', img', vi', ws', pw'⟩)
          · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inl hv, ?_, ?_, hOK⟩
            · rw [clE_go hcF hE.img.wf kt hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            · simp only [BitVec.toNat_setWidth]; lia
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
            xnormt
            xsep hm
  ·
    obtain ⟨-, hfo, -, -⟩ := node_words hiok hv
    replace hfo : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
    have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
      have := rbin_w1 hiok hv; rw [hdiN]; lia
    have hty32 := rbin_lt32 hwf kt
    have hb32 := rbin_lt32 hwf kb
    have hjt : ty < x.img.us.length := by have := kid_facts2 hiok kt; lia
    obtain ⟨vt, hvt⟩ := view_of_isSome kt
    have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
    have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    as_aux_lemma =>
      xstep 6
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
      obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rdi.toBitVec 4 1 rfl hj
      xstep 3
      ·
        have hrt : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty := unit_val (by rw [hdiN]; exact hfo.1) hty32
        have hlow : ty < x.low.toNat := low_lt hrt ‹BitVec.ult _ x.low = true›
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inr hv, ?_, ?_, hE⟩
          · rw [hrt]; exact clE_old hk32.2.low hlow
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
          xnormt
          xsep hm
      generalize hg : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = rt
      have hrt : rt.toNat = ty := by rw [← hg]; exact unit_val (by rw [hdiN]; exact hfo.1) hty32
      rw [← hrt] at hjt
      obtain ⟨rd0, ra0⟩ := hU.unit0 rt hjt
      xrun hk
      ·
        have hcT : fvCut x.st ty = true := by
          have h := ‹x.img.us.getD _ 0#32 &&& 256#32 = 0#32›
          rw [hrt] at h
          exact (rbin_cut_iff hiok hvt).1 h
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inr hv, ?_, ?_, hE⟩
          · rw [hrt]; exact clE_cut hcT
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [ht, rbin_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
          xnormt
          xsep hm
      ·
        have hcF : fvCut x.st ty = false := by
          have h := ‹(x.img.us.getD _ 0#32 &&& 256#32 == 0#32) = false›
          rw [hrt] at h
          exact rbin_cutF hiok hvt h
        xcallHe (hc.go h48) with (CtxArgs.sub x (LS.ofArgs x)) (frame := Fr0)
        case Fr0 =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
        case hd => lia
        case hmem =>
          simp only [ctxGoC, CtxArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hE.img, hE.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrt]; exact hk32.2.sub hE (hk32.2.view hv) (by simp [Node.kids]) (kids_forallE hk32.2.bok.wf (hk32.2.view hv)).1 (by rw [hsiN]; exact Nat.le_succ _)⟩, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
            by rw [hsiN]; exact hc0, by rw [hrt]; exact hcF, hE.len, hnw, hE.memo, hE.stamps, hlim, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e]
          lia
        case hacc =>
          simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hacc', ?_, hwA⟩
          rw [h14]; exact hE.vacc
        case hstk => exact rbin_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hret =>
          intro s' _
          simp only [ctxGoC]
          refine rbin_openE fun st' => rbin_openE fun img' => rbin_openE fun vi' => rbin_openE fun ws' => rbin_openE fun pw' =>
            rbin_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
          simp only [CtxArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
          rw [hrt, hsiN] at hrun
          replace hrun : clGoF2 x.d x.vs ty (cOf t) x.st = _ := hrun
          rw [h14] at hvacc'
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [CtxArgs.sub, LS.ofArgs, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
            Reg64s.set64]
          xrun hk
          xcut (.binT ty b ⟨st', img', vi', ws', pw'⟩)
          · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64⟩, hdiN, hsiN⟩, Or.inr hv, ?_, ?_, hOK⟩
            · rw [clE_go hcF hE.img.wf kt hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            · simp only [BitVec.toNat_setWidth]; lia
          · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, rbin_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
            xnormt
            xsep hm

end ConLecheX86.F2.Prove.Walk.CtxGo
