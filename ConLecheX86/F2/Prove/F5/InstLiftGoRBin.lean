import ConLecheX86.Prove.F5.InstLiftGoRBvar
import ConLecheX86.F2.Prove.F5.InstLiftGoStep
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-! ## Helpers -/

/-- A decoding handle of a well-formed store is below `2^32`. -/
theorem binR_lt32 {st : Store} (hwf : st.WF) {x : Handle} (hs : (st.decodeE x).isSome) : x < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_isSome hs
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hv)).2

/-- A viewed handle lies below the store's top. -/
theorem binR_top {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    h < st.top := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  exact lt_top_of_nodes hwf hent

/-- The cursor test `leaq 1(%rbp), %rsi; cmpq $65535, %rsi; jae ..` not taken: `c + 1 < satLbr`. -/
theorem binR_c1 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < satLbr)
    (h : BitVec.ult (r + 1#64) 65535#64 = true) : c + 1 < satLbr := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  unfold satLbr at *
  omega

/-- The cursor test taken: `c + 1` is `satLbr`. -/
theorem binR_ce {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < satLbr)
    (h : BitVec.ult (r + 1#64) 65535#64 = false) : c + 1 = satLbr := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  unfold satLbr at *
  omega

/-- The rest of the reservation below the five pushed words (at `r` = the entry's `rsp - 40`): the callee's
return slot and the callee's reservation `dd - 48`. -/
theorem binR_split (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have e : r + 40#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [e, il_top8 (q := r) (D := dd - 40) (by omega) (by omega)]
  rw [show dd - 40 - 8 = dd - 48 by omega]

/-- The rest of the reservation below the two words of `inst_lift_go__miss` (at `r` = the entry's `rsp - 40`):
the three cells the arm pushes, the callee's return slot and the callee's reservation `dd - 48`. -/
theorem binR_split16 (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48)))) := by
  have e : r + 40#64 - BitVec.ofNat 64 dd = r + 24#64 - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [e, il_top8 (q := r + 24#64) (D := dd - 16) (by omega) (by omega),
    show r + 24#64 - 8#64 = r + 16#64 by bv_omega]
  rw [il_top8 (q := r + 16#64) (D := dd - 16 - 8) (by omega) (by omega),
    show r + 16#64 - 8#64 = r + 8#64 by bv_omega]
  rw [il_top8 (q := r + 8#64) (D := dd - 16 - 8 - 8) (by omega) (by omega),
    show r + 8#64 - 8#64 = r by bv_omega]
  rw [il_top8 (q := r) (D := dd - 16 - 8 - 8 - 8) (by omega) (by omega)]
  rw [show dd - 16 - 8 - 8 - 8 - 8 = dd - 48 by omega]

macro "binR_af" : tactic => `(tactic| (repeat (first | exact il_af_base _ | refine il_af_cons ?_)))

variable [XHost]

/-- The callee's stack at a call from the entry's `rsp - 40`: the reservation `dd - 48` below its return
slot. -/
theorem binR_stk {dd : Nat} {r q : BitVec 64} (h : StackAt dd r) (hq : q = r - 48#64) (h48 : 48 ≤ dd)
    (hd : dd < 2 ^ 64) : StackAt (dd - 48) q := by
  subst hq
  have e : ((r - 48#64 - BitVec.ofNat 64 (dd - 48)) - (r - BitVec.ofNat 64 dd)).toNat = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  exact ⟨h.1.within (by rw [e]; omega), h.2.within (by rw [e]; omega)⟩

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_binB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (ty b ty' : Nat)
    (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) (.binB ty b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hview, hc1, hty, h12, hb, hrdi32, hext,
    hdty, hls⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have hmk : mk ≤ dd - 48 := by omega
  have hty32 : ty' < 2 ^ 32 := binR_lt32 hls.img.wf hdty
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; bv_omega
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, binR_split _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨⟨res, hhdr⟩, -, hspan, -⟩ := Walk.LiftGo.node_words hiok hv
    have hkid := il_kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    obtain ⟨hwf1, hx1, -⟩ := ilwE_grows' hwf hvs0 kt hty
    obtain ⟨-, -, hd2⟩ := ilwE_grows' hwf1 (hvs0.mono hx1) (isSome_ext hx1 kb) hb
    have hj : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by
      have := Node.units_pos (.e (.lam ty b))
      have hs' : hOf t + (Node.e (.lam ty b)).units ≤ x.img.us.length := hspan
      rw [hbx, hls.grow.len]; omega
    have hold : ls.img.us.getD (hOf t) 0#32 = x.img.us.getD (hOf t) 0#32 :=
      hls.grow.old _ (by rw [hiok.top]; exact binR_top hwf hv)
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 6#8 := by
      rw [hbx, hold]
      apply BitVec.eq_of_toNat_eq
      rw [il_tag8u, hhdr.tag]; rfl
    as_aux_lemma =>
      xrun hk
      xcallHe (cal.lam.mono_room (d' := dd - 48) hmk (by omega)) with
        (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ ILCells s.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
          ILRange s.regs.r14.toBitVec x.top x.cs ∗ R
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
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
        refine Runs.done (Or.inl (il_go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14,
          h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm' ?_))
        binR_af
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.gen, ls.ws⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, ?_, rfl, ?_, ?_⟩
          · rw [il_lam_run hv hty_lt hb_lt hc1 hty hb]; exact hmk'
          · exact (handle_bounds hok'.wf (Walk.internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (hls.vsOK hvs0) (Walk.internE_ext hls.img.wf hmk') hok'
              (cal.keep.lam hmk' hls.img hok' hgr' hls.vok) hls.vacc hgr'
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm
          xnormt
          xsep hm
  ·
    obtain ⟨⟨res, hhdr⟩, -, hspan, -⟩ := Walk.LiftGo.node_words hiok hv
    have hkid := il_kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    obtain ⟨hwf1, hx1, -⟩ := ilwE_grows' hwf hvs0 kt hty
    obtain ⟨-, -, hd2⟩ := ilwE_grows' hwf1 (hvs0.mono hx1) (isSome_ext hx1 kb) hb
    have hj : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by
      have := Node.units_pos (.e (.forallE ty b))
      have hs' : hOf t + (Node.e (.forallE ty b)).units ≤ x.img.us.length := hspan
      rw [hbx, hls.grow.len]; omega
    have hold : ls.img.us.getD (hOf t) 0#32 = x.img.us.getD (hOf t) 0#32 :=
      hls.grow.old _ (by rw [hiok.top]; exact binR_top hwf hv)
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by
      rw [hbx, hold]
      apply BitVec.eq_of_toNat_eq
      rw [il_tag8u, hhdr.tag]; rfl
    have hX6 : (BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 6#8) = false := by
      rw [hX]; decide
    as_aux_lemma =>
      xrun hk
      xcallHe (cal.pi.mono_room (d' := dd - 48) hmk (by omega)) with
        (⟨ls.st, ls.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ ILCells s.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
          ILRange s.regs.r14.toBitVec x.top x.cs ∗ R
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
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
        refine Runs.done (Or.inl (il_go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14,
          h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm' ?_))
        binR_af
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.gen, ls.ws⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, ?_, rfl, ?_, ?_⟩
          · rw [il_forallE_run hv hty_lt hb_lt hc1 hty hb]; exact hmk'
          · exact (handle_bounds hok'.wf (Walk.internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (hls.vsOK hvs0) (Walk.internE_ext hls.img.wf hmk') hok'
              (cal.keep.pi hmk' hls.img hok' hgr' hls.vok) hls.vacc hgr'
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_binT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) (.binT ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hview, hty, hrdi32, hls⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact hacc.of_geom hls.grow.len hls.grow.tabs
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; bv_omega
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ht, binR_split _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, hfo, hnl, -⟩ := Walk.LiftGo.node_words hls.img hv'
    have hnl' : hOf t + 3 ≤ ls.img.us.length := hnl
    replace hfo : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo.2
    have hkid := il_kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    obtain ⟨-, -, hdty⟩ := ilwE_grows' hwf hvs0 kt hty
    have kb' := isSome_ext hls.ext kb
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by
      rw [hbx]; omega
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjb : b < ls.img.us.length := by have := (kid_facts2 hls.img kb').2.1; omega
    obtain ⟨vb, hvb⟩ := view_of_isSome kb'
    have hlbr := Walk.LiftGo.range_half hls.img hvb
    have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
      have h0 : cOf t < 65535 := hc0
      rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; omega
    as_aux_lemma =>
      xrun hk
      · have hc1 := binR_c1 hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg, hbx]; exact unit_val hfo hb32
        rw [← hrb] at hjb
        have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
            (ls.img.us.getD rb.toNat 0#32 >>> 16)))).toNat = ls.st.lbr b := by
          rw [rng64u, hrb]; exact hlbr
        xrun hk
        ·
          have hle : ls.st.lbr b ≤ cOf t + 1 := by
            have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = false›
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
            rw [hlbrv, hrsi] at h
            exact h
          have hcT : lbrCut ls.st b (cOf t + 1) = true := by
            rw [LiftGo.cut_iff hc1]; exact decide_eq_true hle
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inl hv, hc0, hty,
              ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · rw [hrb]; exact ilwE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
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
            rw [LiftGo.cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
          xcallHe (cal.go h48) with (GoArgs.sub x ls) (frame := F)
          case F =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => omega
          case hmem =>
            simp only [instLiftGoC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange,
              callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
              by rw [hrsi]; exact Or.inl hc1, by rw [hrb, hrsi]; exact hcF, htop,
              fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo, hls.stamps, hlim48, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
              rw [hsp]; bv_omega
            rw [e]
            omega
          case hacc =>
            simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA, hracc⟩
            rw [h14]; exact hls.vacc
          case hstk => exact binR_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by binR_af)))
          case hret =>
            intro s' _
            simp only [instLiftGoC]
            refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
              ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
            simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb, hrsi] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [GoArgs.sub, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry,
              Reg64s.get64, Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
                hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inl hv,
                hc0, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty, hOK⟩
              · simp only [BitVec.toNat_setWidth]; omega
              · rw [ilwE_go hcF, hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              · simp only [BitVec.toNat_setWidth]; omega
            · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm
      ·
        have hce := binR_ce hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg, hbx]; exact unit_val hfo hb32
        rw [← hrb] at hjb
        have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
            (ls.img.us.getD rb.toNat 0#32 >>> 16)))).toNat = ls.st.lbr b := by
          rw [rng64u, hrb]; exact hlbr
        xrun hk
        ·
          have hle : ls.st.lbr b < satLbr := by
            have h := edge_ne hlbrv ‹_›
            exact h
          have hcT : lbrCut ls.st b (cOf t + 1) = true := edge_cut (by omega) hle
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inl hv, hc0, hty,
              ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · rw [hrb]; exact ilwE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
            xnormt
            xsep hm
        ·
          have hlt : ls.st.lbr b = satLbr := edge_eq hlbrv ‹_›
          have hcF : lbrCut ls.st b satLbr = false := edge_go hlt
          xcallHe (cal.edge h48) with (GoArgs.sub x ls) (frame := F)
          case F =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => omega
          case hmem =>
            simp only [instLiftGoEC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange,
              callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
              by rw [hrb]; exact hcF, htop,
              fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo, hls.stamps, hlim48, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
              rw [hsp]; bv_omega
            rw [e]
            omega
          case hacc =>
            simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA, hracc⟩
            rw [h14]; exact hls.vacc
          case hstk => exact binR_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by binR_af)))
          case hret =>
            intro s' _
            simp only [instLiftGoEC]
            refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
              ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
            simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [GoArgs.sub, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry,
              Reg64s.get64, Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
                hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inl hv,
                hc0, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty, hOK⟩
              · simp only [BitVec.toNat_setWidth]; omega
              · rw [hce, ilwE_go hcF, hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              · simp only [BitVec.toNat_setWidth]; omega
            · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm

  ·
    have hv' := hls.ext.viewE? hv
    obtain ⟨-, hfo, hnl, -⟩ := Walk.LiftGo.node_words hls.img hv'
    have hnl' : hOf t + 3 ≤ ls.img.us.length := hnl
    replace hfo : ls.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := hfo.2
    have hkid := il_kids_lt hwf hv
    have hty_lt : ty < hOf t := hkid ty (by simp [Node.kids])
    have hb_lt : b < hOf t := hkid b (by simp [Node.kids])
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    obtain ⟨-, -, hdty⟩ := ilwE_grows' hwf hvs0 kt hty
    have kb' := isSome_ext hls.ext kb
    have hj : s.regs.rbx.toBitVec.toNat + 2 < ls.img.us.length := by
      rw [hbx]; omega
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjb : b < ls.img.us.length := by have := (kid_facts2 hls.img kb').2.1; omega
    obtain ⟨vb, hvb⟩ := view_of_isSome kb'
    have hlbr := Walk.LiftGo.range_half hls.img hvb
    have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
      have h0 : cOf t < 65535 := hc0
      rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; omega
    as_aux_lemma =>
      xrun hk
      · have hc1 := binR_c1 hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg, hbx]; exact unit_val hfo hb32
        rw [← hrb] at hjb
        have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
            (ls.img.us.getD rb.toNat 0#32 >>> 16)))).toNat = ls.st.lbr b := by
          rw [rng64u, hrb]; exact hlbr
        xrun hk
        ·
          have hle : ls.st.lbr b ≤ cOf t + 1 := by
            have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) _ = false›
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
            rw [hlbrv, hrsi] at h
            exact h
          have hcT : lbrCut ls.st b (cOf t + 1) = true := by
            rw [LiftGo.cut_iff hc1]; exact decide_eq_true hle
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inr hv, hc0, hty,
              ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · rw [hrb]; exact ilwE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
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
            rw [LiftGo.cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
          xcallHe (cal.go h48) with (GoArgs.sub x ls) (frame := F)
          case F =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => omega
          case hmem =>
            simp only [instLiftGoC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange,
              callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
              by rw [hrsi]; exact Or.inl hc1, by rw [hrb, hrsi]; exact hcF, htop,
              fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo, hls.stamps, hlim48, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
              rw [hsp]; bv_omega
            rw [e]
            omega
          case hacc =>
            simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA, hracc⟩
            rw [h14]; exact hls.vacc
          case hstk => exact binR_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by binR_af)))
          case hret =>
            intro s' _
            simp only [instLiftGoC]
            refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
              ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
            simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb, hrsi] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [GoArgs.sub, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry,
              Reg64s.get64, Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
                hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inr hv,
                hc0, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty, hOK⟩
              · simp only [BitVec.toNat_setWidth]; omega
              · rw [ilwE_go hcF, hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              · simp only [BitVec.toNat_setWidth]; omega
            · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm
      ·
        have hce := binR_ce hbp hc0 ‹_›
        generalize hg : BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = rb
        have hrb : rb.toNat = b := by rw [← hg, hbx]; exact unit_val hfo hb32
        rw [← hrb] at hjb
        have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
            (ls.img.us.getD rb.toNat 0#32 >>> 16)))).toNat = ls.st.lbr b := by
          rw [rng64u, hrb]; exact hlbr
        xrun hk
        ·
          have hle : ls.st.lbr b < satLbr := by
            have h := edge_ne hlbrv ‹_›
            exact h
          have hcT : lbrCut ls.st b (cOf t + 1) = true := edge_cut (by omega) hle
          xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ls)
          · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
              hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inr hv, hc0, hty,
              ?_, ?_, ?_, Ext.refl _, hdty, hls⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · rw [hrb]; exact ilwE_cut hcT
            · rw [hrb]; exact hb32
          · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
            xnormt
            xsep hm
        ·
          have hlt : ls.st.lbr b = satLbr := edge_eq hlbrv ‹_›
          have hcF : lbrCut ls.st b satLbr = false := edge_go hlt
          xcallHe (cal.edge h48) with (GoArgs.sub x ls) (frame := F)
          case F =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
          case hd => omega
          case hmem =>
            simp only [instLiftGoEC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange,
              callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hls.img, hls.vok, by rw [hrb]; exact hb32, by rw [hrb]; exact kb',
              by rw [hrb]; exact hcF, htop,
              fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo, hls.stamps, hlim48, ?_⟩
            intro _
            have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
              rw [hsp]; bv_omega
            rw [e]
            omega
          case hacc =>
            simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hacc', ?_, hwA, hracc⟩
            rw [h14]; exact hls.vacc
          case hstk => exact binR_stk hstk hq h48 hd64
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by binR_af)))
          case hret =>
            intro s' _
            simp only [instLiftGoEC]
            refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
              ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
            obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
            simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
            rw [hrb] at hrun
            rw [h14] at hvacc'
            obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) kb' hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
            have hr32 := (kid_facts2 hok' hdr).2.2
            simp only [GoArgs.sub, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry,
              Reg64s.get64, Reg64s.set64]
            xrun hk
            xcut (.binB ty b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
            · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
                hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, Or.inr hv,
                hc0, hty, ?_, ?_, ?_, hX, isSome_ext hX hdty, hOK⟩
              · simp only [BitVec.toNat_setWidth]; omega
              · rw [hce, ilwE_go hcF, hrun]
                simp only [BitVec.toNat_setWidth]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              · simp only [BitVec.toNat_setWidth]; omega
            · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, binR_split _ h48 hd64, ← h14, ← h15]
              xnormt
              xsep hm

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (ty b : Nat) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) (.bin ty b) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hdi, hsi, hbx0, hbp0, h120, hview⟩ := hpre
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hiok hvok hvacc hwl hmo hsl
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hacc
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hwf := hiok.wf
  have h48 : 48 ≤ dd := by omega
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 40#64 := by rw [hsp]; bv_omega
  have hq : s.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [hsp]; bv_omega
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by omega)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; bv_omega
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [← h14, ← h15, ht, binR_split16 _ h48 hd64]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨-, hfo, hnl, -⟩ := Walk.LiftGo.node_words hiok hv
    have hnl' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hnl
    replace hfo : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty := hfo.1
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
      rw [hdi]; omega
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjt : ty < x.img.us.length := by have := (kid_facts2 hiok kt).2.1; omega
    obtain ⟨vt, hvt⟩ := view_of_isSome kt
    have hlbr := Walk.LiftGo.range_half hiok hvt
    have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
    have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
    have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; bv_omega
    as_aux_lemma =>
      xrun hk
      generalize hg : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = rt
      have hrt : rt.toNat = ty := by rw [← hg, hdiN]; exact unit_val hfo hty32
      rw [← hrt] at hjt
      have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD rt.toNat 0#32 >>> 16)))).toNat = x.st.lbr ty := by
        rw [rng64u, hrt]; exact hlbr
      xrun hk
      ·
        have hle : x.st.lbr ty ≤ cOf t := by
          have h := ‹s.regs.rsi.toBitVec.ult _ = false›
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
          rw [hlbrv, hsiN] at h
          exact h
        have hcT : lbrCut x.st ty (cOf t) = true := by rw [LiftGo.cut_iff hc0]; exact decide_eq_true hle
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hdiN, hsiN⟩, Or.inl hv,
            ?_, ?_, hE⟩
          · rw [hrt]; exact ilwE_cut hcT
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells,
            LS.ofArgs]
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
          rw [LiftGo.cut_iff hc0]; exact decide_eq_false (Nat.not_le.mpr hlt)
        xcallHe (cal.go h48) with (GoArgs.sub x (LS.ofArgs x)) (frame := F)
        case F =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
        case hd => omega
        case hmem =>
          simp only [instLiftGoC, GoArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, ILCells,
            ILRange, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hE.img, hE.vok, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
            by rw [hsiN]; exact Or.inl hc0, by rw [hrt, hsiN]; exact hcF, htop, hcs, hE.len, hnw, hE.memo,
            hE.stamps, hlim48, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [hsp]; bv_omega
          rw [e]
          omega
        case hacc =>
          simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hacc', ?_, hwA, hracc⟩
          rw [h14]; exact hE.vacc
        case hstk => exact binR_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by binR_af)))
        case hret =>
          intro s' _
          simp only [instLiftGoC]
          refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
            ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
          simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
          rw [hrt, hsiN] at hrun
          replace hrun : ilw x.vs ty (cOf t) x.st = _ := hrun
          rw [h14] at hvacc'
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hvs0 kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [GoArgs.sub, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry,
            Reg64s.get64, Reg64s.set64]
          xrun hk
          xcut (.binT ty b ⟨st', img', vi', gen', ws'⟩)
          · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hdiN, hsiN⟩, Or.inl hv,
              ?_, ?_, hOK⟩
            · rw [ilwE_go hcF, hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            · simp only [BitVec.toNat_setWidth]; omega
          · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
            xnormt
            xsep hm
  ·
    obtain ⟨-, hfo, hnl, -⟩ := Walk.LiftGo.node_words hiok hv
    have hnl' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hnl
    replace hfo : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 ty := hfo.1
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by
      rw [hdi]; omega
    have hty32 := binR_lt32 hwf kt
    have hb32 := binR_lt32 hwf kb
    have hjt : ty < x.img.us.length := by have := (kid_facts2 hiok kt).2.1; omega
    obtain ⟨vt, hvt⟩ := view_of_isSome kt
    have hlbr := Walk.LiftGo.range_half hiok hvt
    have hsiN : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
    have hdiN : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
    have hsp40 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; bv_omega
    as_aux_lemma =>
      xrun hk
      generalize hg : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = rt
      have hrt : rt.toNat = ty := by rw [← hg, hdiN]; exact unit_val hfo hty32
      rw [← hrt] at hjt
      have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD rt.toNat 0#32 >>> 16)))).toNat = x.st.lbr ty := by
        rw [rng64u, hrt]; exact hlbr
      xrun hk
      ·
        have hle : x.st.lbr ty ≤ cOf t := by
          have h := ‹s.regs.rsi.toBitVec.ult _ = false›
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
          rw [hlbrv, hsiN] at h
          exact h
        have hcT : lbrCut x.st ty (cOf t) = true := by rw [LiftGo.cut_iff hc0]; exact decide_eq_true hle
        xcut (.binT ty b (LS.ofArgs x))
        · refine ⟨⟨⟨hsp40, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hdiN, hsiN⟩, Or.inr hv,
            ?_, ?_, hE⟩
          · rw [hrt]; exact ilwE_cut hcT
          · rw [hrt]; exact hty32
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells,
            LS.ofArgs]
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
          rw [LiftGo.cut_iff hc0]; exact decide_eq_false (Nat.not_le.mpr hlt)
        xcallHe (cal.go h48) with (GoArgs.sub x (LS.ofArgs x)) (frame := F)
        case F =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
        case hd => omega
        case hmem =>
          simp only [instLiftGoC, GoArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, ILCells,
            ILRange, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
          xent
        case hal => exact hal0
        case hdf => exact hdf
        case hargs =>
          simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hE.img, hE.vok, by rw [hrt]; exact hty32, by rw [hrt]; exact kt,
            by rw [hsiN]; exact Or.inl hc0, by rw [hrt, hsiN]; exact hcF, htop, hcs, hE.len, hnw, hE.memo,
            hE.stamps, hlim48, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [hsp]; bv_omega
          rw [e]
          omega
        case hacc =>
          simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hacc', ?_, hwA, hracc⟩
          rw [h14]; exact hE.vacc
        case hstk => exact binR_stk hstk hq h48 hd64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by binR_af)))
        case hret =>
          intro s' _
          simp only [instLiftGoC]
          refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
            ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
          simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
          rw [hrt, hsiN] at hrun
          replace hrun : ilw x.vs ty (cOf t) x.st = _ := hrun
          rw [h14] at hvacc'
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hvs0 kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [GoArgs.sub, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry,
            Reg64s.get64, Reg64s.set64]
          xrun hk
          xcut (.binT ty b ⟨st', img', vi', gen', ws'⟩)
          · refine ⟨⟨⟨hsp40, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut,
              hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hdiN, hsiN⟩, Or.inr hv,
              ?_, ?_, hOK⟩
            · rw [ilwE_go hcF, hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            · simp only [BitVec.toNat_setWidth]; omega
          · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, binR_split _ h48 hd64, ← h14, ← h15, ← hbx0, ← hbp0, ← h120]
            xnormt
            xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
