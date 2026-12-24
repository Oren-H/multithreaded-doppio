import ConLecheX86.Prove.F5.InstLiftGoRApp
import ConLecheX86.F2.Prove.F5.InstLiftGoStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_appA {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.appA f a f' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, h1, h12, h2, hdi32, hext, hdf', hls⟩ :=
    hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hka := Walk.kids_app hiok.wf hv
  have hfh : f < hOf t := il_kids_lt hiok.wf hv f (by simp [Node.kids])
  have hah : a < hOf t := il_kids_lt hiok.wf hv a (by simp [Node.kids])
  obtain ⟨hwf1, hX1, -⟩ := ilwE_grows' hiok.wf hvs0 hka.1 h1
  obtain ⟨-, -, hda'⟩ := ilwE_grows' hwf1 (hvs0.mono hX1) (isSome_ext hX1 hka.2) h2
  have hrun := il_app_run hv hfh hah h1 h2
  have hf32 := (kid_facts2 hls.img hdf').2.2
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  simp only [Mem5, Pushed5, LSCells, ILCells]
  rw [appR_split _ (D := mk) (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcallHe cal.app with (⟨ls.st, ls.img, f', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
    case F =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 dd) (dd - 48 - mk) ∗
        V.cells s.regs.r14.toBitVec ls.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ ls.gen.walk) ∗ Walk.Wn.NumCells s.regs.r14.toBitVec ls.gen.nst ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* ls.ws) ∗ ILRange s.regs.r14.toBitVec x.top x.cs ∗ R
    case hd => have := x.lim.isLt; lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hls.img, hdf', hda', ?_, ?_⟩
      · simp only [BitVec.toNat_setWidth]; lia
      · simp only [BitVec.toNat_setWidth]; lia
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact StoreAcc2.of_grow hacc hls.grow
    case hstk =>
      show StackAt mk (s.regs.rsp.toBitVec - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact appR_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (il_go_end ⟨by rw [hends.1]; exact GiveUp.exhausted,
        hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
        kept_trans hkept hends.2.2.2.2.2⟩ hm' ?_))
      appR_af
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.binC]
      refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_pure fun hφ => ?_
      obtain ⟨hmk, hok', hgr⟩ := hφ
      simp only [afterCall] at hmk
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hdf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hda'
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hls.img.wf hef hea hmk
      have hr32 := (kid_facts2 hok' (by rw [hdec]; rfl)).2.2
      have hvok' := cal.keep.app hmk hls.img hok' hgr hls.vok
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      xrun hk
      xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.gen, ls.ws⟩)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, ?_, rfl, hr32,
          LS.OK.after_mk hls (hls.vsOK hvs0) hX hok' hvok' hls.vacc hgr⟩
        rw [hrun]; exact hmk
      · simp only [Mem5, Pushed5, LSCells, ILCells]
        rw [appR_split _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm

omit [XHost] in
/-- Unit `h + 2` of a viewed application in a grown image is its argument child `a`, inside the arena. -/
theorem appR_word1 {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    img'.us.getD (h + 2) 0 = BitVec.ofNat 32 a ∧ h + 3 ≤ img'.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨-, hf, hlen, hh⟩ := Walk.LiftGo.node_words hok hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have hspan := hok.wf2.span h ent hent
  rw [hev] at hspan
  simp only [Node.units, Node.small, Handle, ite_true] at hspan hlen hh
  have htop : (h : Nat) + 2 < img.top := by rw [hok.top]; lia
  have hl : img'.us.length = img.us.length := hg.len
  exact ⟨(hg.old (h + 2) htop).trans hf.2, by lia, hh⟩

omit [XHost] in
theorem appR_lbrU (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16)))).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 := by
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, ConLecheX86.Prove.Store.fld, hdrAt,
    Nat.shiftRight_eq_div_pow]
  lia

set_option maxHeartbeats 4000000 in
theorem r_appF {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (f a : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, h1, hdi32, hls⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hka := Walk.kids_app hiok.wf hv
  have hda := isSome_ext hls.ext hka.2
  obtain ⟨-, -, hdf'⟩ := ilwE_grows' hiok.wf hvs0 hka.1 h1
  obtain ⟨va, hva⟩ := view_of_isSome hda
  have hlbr := Walk.LiftGo.range_half hls.img hva
  have ha32 := kid_facts2 hls.img hda
  obtain ⟨hw1, hlen3, hh32'⟩ := appR_word1 hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hf32 := (kid_facts2 hiok hka.1).2.2
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := by
    rw [hbx]; exact unit_val hw1 ha32.2.2
  have hal32 := ha32.2.1
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr a := by
    rw [hrdi, appR_lbrU]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [appR_room _ (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      have hle : ls.st.lbr a ≤ cOf t := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcT : lbrCut ls.st a (cOf t) = true := by
        rw [LiftGo.cut_iff hc0]; exact decide_eq_true hle
      xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_,
          Ext.refl _, hdf', hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact ha32.2.2
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hlt : cOf t < ls.st.lbr a := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcF : lbrCut ls.st a (cOf t) = false := by
        rw [LiftGo.cut_iff hc0]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine wpS_callD ?htgt (cal.go (by lia)) (x := (GoArgs.sub x ls)) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoC, GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws,
          GoArgs.sub_gen, GoArgs.sub_wbase, GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs,
          StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoC, GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws,
          GoArgs.sub_gen, GoArgs.sub_wbase, GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact ha32.2.2, by rw [hrdi]; exact hda,
          by rw [hbp]; exact Or.inl hc0, by rw [hrdi, hbp]; exact hcF, htop,
          fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo', hls.stamps, hlim48, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoC, GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws,
          GoArgs.sub_gen, GoArgs.sub_wbase, GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, ⟨hwA.1, hwA.2⟩, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept) hm' (by appR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := ls) hw hls (by lia) hd64 h14 h15 hkept hsp hrdi hbp (frame_down ht)
          (fun _ hx2 hw2 e => back_app2 hv hiok.wf hvs0 h1 hx2 hw2 hcF e))))
      case hret =>
        intro s' _
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
          ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen,
          GoArgs.sub_wbase, GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs, callEntry,
          afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hbp] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hda hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen,
          GoArgs.sub_wbase, GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs, ILCells,
          ILRange, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hc0, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_,
            hX, isSome_ext hX hdf', hOK⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
          xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
