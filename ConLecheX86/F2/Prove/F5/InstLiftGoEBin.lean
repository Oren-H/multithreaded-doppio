import ConLecheX86.F2.Prove.F5.InstLiftGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- A binder node in the image: the units of its type and its body; both decode and lie below it. -/
theorem bin_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty b : Nat}
    (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) :
    img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧ h + 3 ≤ img.us.length ∧
      (st.decodeE ty).isSome ∧ (st.decodeE b).isSome ∧ ty < h ∧ b < h := by
  rcases hv with hv | hv
  · obtain ⟨-, hf, hl, -⟩ := Walk.LiftGo.node_words hok hv
    obtain ⟨kt, kb⟩ := kids_lam hok.wf hv
    have hkid := il_kids_lt hok.wf hv
    exact ⟨hf.1, hf.2, hl, kt, kb, hkid ty (by simp [Node.kids]), hkid b (by simp [Node.kids])⟩
  · obtain ⟨-, hf, hl, -⟩ := Walk.LiftGo.node_words hok hv
    obtain ⟨kt, kb⟩ := kids_forallE hok.wf hv
    have hkid := il_kids_lt hok.wf hv
    exact ⟨hf.1, hf.2, hl, kt, kb, hkid ty (by simp [Node.kids]), hkid b (by simp [Node.kids])⟩

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (ty b : Nat) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.bin ty b) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hbx⟩, hview⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  obtain ⟨hu1, -, hlen3, kt, -, -, -⟩ := bin_node hiok hview
  obtain ⟨vt, hvt⟩ := view_of_isSome kt
  have hlbr := Walk.LiftGo.range_half hiok hvt
  have ht32 := kid_facts2 hiok kt
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hrdi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty := by
    rw [hbx]; exact unit_val hu1 ht32.2.2
  have htl := ht32.2.1
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat
      0#32 >>> 16)))).toNat = x.st.lbr ty := by
    rw [hrdi, appR_lbrU]; exact hlbr
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [appR_room _ (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      have hle : x.st.lbr ty < satLbr := edge_ne hlbrv ‹_›
      have hcT : lbrCut x.st ty satLbr = true := edge_cut (Nat.le_refl _) hle
      xcut (.binT ty b (LS.ofArgs x))
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hbx⟩, hview, ?_, ?_, hE⟩
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact ht32.2.2
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hcF : lbrCut x.st ty satLbr = false := edge_go (edge_eq hlbrv ‹_›)
      refine wpS_callD ?htgt (cal.edge (by lia)) (x := (GoArgs.sub x (LS.ofArgs x))) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoEC, GoArgs.sub, LS.ofArgs, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hE.img, hE.vok, by rw [hrdi]; exact ht32.2.2, by rw [hrdi]; exact kt, by rw [hrdi]; exact hcF, htop, hcs,
          hE.len, hnw, hE.memo', hE.stamps, hlim48, ?_, by have := cal.room; lia⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hE.vacc, hwA, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept) hm' (by appR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := LS.ofArgs x) hw hE (by lia) hd64 h14 h15 hkept hsp hrdi rfl (frame_down ht)
          (fun _ hx2 _ e => back_bin1 hview hiok.wf hx2 hcF e))))
      case hret =>
        intro s' _
        simp only [instLiftGoEC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
          ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi] at hrun
        replace hrun : ilw x.vs ty satLbr x.st = _ := hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hvs0 kt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.binT ty b ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
            hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hbx⟩, hview, ?_, ?_, hOK⟩
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_binT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (ty b : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.binT ty b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hbx⟩, hview, h1, hdi32, hls⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  obtain ⟨-, -, -, kt, kb0, hty_lt, hb_lt⟩ := bin_node hiok hview
  obtain ⟨-, -, hdty⟩ := ilwE_grows' hiok.wf hvs0 kt h1
  have hview' := hview.imp (fun h => hls.ext.viewE? h) (fun h => hls.ext.viewE? h)
  obtain ⟨-, hu2, hlen3, -, kb, -, -⟩ := bin_node hls.img hview'
  have hb32 := (kid_facts2 hls.img kb).2.2
  have hrsi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b := by
    rw [hbx]; exact unit_val hu2 hb32
  have hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc'
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hmk : mk ≤ dd - 48 := by lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hj : s.regs.rbx.toBitVec.toNat < ls.img.us.length := by rw [hbx]; lia
  simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [appR_room _ (by lia) hd64]
  rw [← h14, ← h15, ht]
  xnormt
  rcases hview with hv | hv
  ·
    obtain ⟨⟨res, hhdr⟩, -, -, -⟩ := Walk.LiftGo.node_words hls.img (hls.ext.viewE? hv)
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 6#8 := by
      rw [hbx]
      apply BitVec.eq_of_toNat_eq
      rw [il_tag8u, hhdr.tag]; rfl
    as_aux_lemma =>
      xrun hk
      xcallHe (cal.lam.mono_room (d' := dd - 48) hmk (by lia)) with
        (⟨ls.st, ls.img, s.regs.rdi.toBitVec.toNat, b⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ ILCells s.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
          ILRange s.regs.r14.toBitVec x.top x.cs ∗ R
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hls.img, hdty, kb, trivial, hrsi⟩
      case hacc => exact hacc'
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14,
          h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm' ?_))
        appR_af
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.gen, ls.ws⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
            hstk, hiok, hd64, htop, hcs, hracc, hE⟩, ?_, rfl, ?_, ?_⟩
          · rw [il_lam_edge hv hty_lt hb_lt h1]; exact hmk'
          · exact (handle_bounds hok'.wf (Walk.internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (hls.vsOK hvs0) (Walk.internE_ext hls.img.wf hmk') hok'
              (cal.keep.lam hmk' hls.img hok' hgr' hls.vok) hls.vacc hgr'
        · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm
          xnormt
          xsep hm
  ·
    obtain ⟨⟨res, hhdr⟩, -, -, -⟩ := Walk.LiftGo.node_words hls.img (hls.ext.viewE? hv)
    have hX : BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by
      rw [hbx]
      apply BitVec.eq_of_toNat_eq
      rw [il_tag8u, hhdr.tag]; rfl
    have hX6 : (BitVec.setWidth 8 (ls.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 6#8) = false := by
      rw [hX]; decide
    as_aux_lemma =>
      xrun hk
      xcallHe (cal.pi.mono_room (d' := dd - 48) hmk (by lia)) with
        (⟨ls.st, ls.img, s.regs.rdi.toBitVec.toNat, b⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ ILCells s.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
          ILRange s.regs.r14.toBitVec x.top x.cs ∗ R
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hls.img, hdty, kb, trivial, hrsi⟩
      case hacc => exact hacc'
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14,
          h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm' ?_))
        appR_af
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.gen, ls.ws⟩)
        · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
            hstk, hiok, hd64, htop, hcs, hracc, hE⟩, ?_, rfl, ?_, ?_⟩
          · rw [il_forallE_edge hv hty_lt hb_lt h1]; exact hmk'
          · exact (handle_bounds hok'.wf (Walk.internE_node hls.img.wf hmk')).2
          · exact LS.OK.after_mk hls (hls.vsOK hvs0) (Walk.internE_ext hls.img.wf hmk') hok'
              (cal.keep.pi hmk' hls.img hok' hgr' hls.vok) hls.vacc hgr'
        · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
