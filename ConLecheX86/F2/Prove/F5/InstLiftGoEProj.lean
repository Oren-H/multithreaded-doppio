import ConLecheX86.F2.Prove.F5.InstLiftGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region `proj`**: the structure. -/
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (sn i e : Nat) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.proj sn i e) := by
  xenter hk
  obtain ⟨⟨hF, hbx⟩, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64,
    htop, hcs, hracc, hE⟩ := id hF
  obtain ⟨ls, hlsI⟩ : ∃ ls, ls = LS.ofArgs x := ⟨_, rfl⟩
  rw [← hlsI]
  have hls : LS.OK x t.regs.r14.toBitVec ls := by rw [hlsI]; exact hE
  have hs0 : ls.st = x.st := by rw [hlsI]; rfl
  have hwf := hiok.wf
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  obtain ⟨hdsn, hde⟩ := Walk.kids_proj hwf hv
  have hkl := il_kids_lt hwf hv
  have hsnh : @LT.lt Nat instLTNat sn (hOf t) := hkl sn (by simp [Node.kids])
  have heh : @LT.lt Nat instLTNat e (hOf t) := hkl e (by simp [Node.kids])
  have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := Nat.lt_trans hsnh hh32
  have he32 : @LT.lt Nat instLTNat e (2 ^ 32) := Nat.lt_trans heh hh32
  have hv1 := projR_view_ext hls.ext hv
  obtain ⟨-, hfo, hlen, -⟩ := Walk.LiftGo.node_words hls.img hv1
  have hfo' : u64At ls.img.us (hOf t + 2) = pack sn e ∧ u64At ls.img.us (hOf t + 6) = BitVec.ofNat 64 i := hfo
  have hlen8 : hOf t + 8 ≤ ls.img.us.length := hlen
  obtain ⟨-, hu⟩ := u64At_pack hfo'.1 hsn32 he32
  have hdch := isSome_ext hls.ext hde
  obtain ⟨vc, hvc⟩ := view_of_isSome hdch
  have hlbr := Walk.LiftGo.range_half hls.img hvc
  have hch := kid_facts2 hls.img hdch
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [hbx]; exact unit_val hu hch.2.2
  have hjn : s.regs.rbx.toBitVec.toNat + 3 < ls.img.us.length := by rw [hbx]; lia
  have hchl := hch.2.1
  have hjc : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat <
      ls.img.us.length := by rw [hrdi]; lia
  have hlbrc : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr e := by
    rw [hrdi, appR_lbrU]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [appR_room _ h48 hd64]
  rw [← h14, ← h15]
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      have hcT : lbrCut ls.st e satLbr = true := edge_cut (Nat.le_refl _) (edge_ne hlbrc (by assumption))
      xcut (.projE sn i e ls)
      · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hbx⟩, hv,
          by rw [hrdi, ← hs0]; exact ilwE_cut hcT, by rw [hrdi]; exact hch.2.2, hls⟩
      · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [appR_room _ h48 hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hcF : lbrCut ls.st e satLbr = false := edge_go (edge_eq hlbrc (by assumption))
      refine wpS_callD ?htgt (cal.edge h48) (x := (GoArgs.sub x ls)) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoEC, GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen, GoArgs.sub_wbase,
          GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs,
          StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoEC, GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen, GoArgs.sub_wbase,
          GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact hch.2.2, by rw [hrdi]; exact hdch, by rw [hrdi]; exact hcF, htop,
          fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo', hls.stamps, hlim, ?_, by have := cal.room; lia⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoEC, GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen, GoArgs.sub_wbase,
          GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept) hm' (by appR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := ls) hw hls h48 hd64 h14 h15 hkept hsp hrdi rfl (frame_down ht)
          (fun _ hx2 _ e => back_proj hv hiok.wf (by rw [← hs0]; exact hx2) (by rw [← hs0]; exact hcF) (by rw [← hs0]; exact e)))))
      case hret =>
        intro s' _
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
          ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen, GoArgs.sub_wbase,
          GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs, callEntry,
          afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hdch hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = s'.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        simp only [GoArgs.sub_st, GoArgs.sub_img, GoArgs.sub_vi, GoArgs.sub_ws, GoArgs.sub_gen, GoArgs.sub_wbase,
          GoArgs.sub_lim, GoArgs.sub_cs, GoArgs.sub_top, GoArgs.sub_vs, ILCells,
          ILRange, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.projE sn i e ⟨st', img', vi', gen', ws'⟩)
        · exact ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hh32, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hbx⟩, hv,
            by rw [hrax, ← hs0, ilwE_go hcF]; exact hrun, by rw [hrax]; exact hr32, hOK⟩
        · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ h48 hd64, ← h14, ← h15, ht]
          xnormt
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region `projE`**: the maker. -/
theorem r_projE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (sn i e : Nat)
    (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.projE sn i e ls) := by
  xenter hk
  obtain ⟨⟨hF, hbx⟩, hv, hr1, he'32, hls⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64,
    htop, hcs, hracc, hE⟩ := id hF
  have hwf := hiok.wf
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  obtain ⟨hdsn, hde⟩ := Walk.kids_proj hwf hv
  have hkl := il_kids_lt hwf hv
  have hsnh : @LT.lt Nat instLTNat sn (hOf t) := hkl sn (by simp [Node.kids])
  have heh : @LT.lt Nat instLTNat e (hOf t) := hkl e (by simp [Node.kids])
  have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := Nat.lt_trans hsnh hh32
  have he32 : @LT.lt Nat instLTNat e (2 ^ 32) := Nat.lt_trans heh hh32
  have hv1 := projR_view_ext hls.ext hv
  obtain ⟨-, hfo, hlen, -⟩ := Walk.LiftGo.node_words hls.img hv1
  have hfo' : u64At ls.img.us (hOf t + 2) = pack sn e ∧ u64At ls.img.us (hOf t + 6) = BitVec.ofNat 64 i := hfo
  have hlen8 : hOf t + 8 ≤ ls.img.us.length := hlen
  have hi64 := projR_fits hwf hv
  obtain ⟨hu2, -⟩ := u64At_pack hfo'.1 hsn32 he32
  obtain ⟨-, -, hd2⟩ := ilwE_grows' hwf hvs0 hde hr1
  have hd1 := isSomeN_ext hls.ext hdsn
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hmk := Contract.Meets.mono_room cal.proj (d' := dd - 48) (by lia) (by lia)
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have e_sn : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn := by
    rw [hbx]; exact unit_val hu2 hsn32
  have e_i : (u64At ls.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i := by
    rw [hbx, hfo'.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have e_e : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [appR_room _ h48 hd64]
  rw [← h14, ← h15]
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcallHe hmk with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := F)
    case F =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ ILCells s.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
          ILRange s.regs.r14.toBitVec x.top x.cs ∗ R
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, sepConj_emp]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [e_sn, e_e]
      exact ⟨hls.img, hls.vok, cal.decl _ _ _ hls.vok, hd1, hd2⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [h14, h15]
      exact ⟨hacc2, hls.vacc, trivial⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
      rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact appR_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, he14, he15, hedf, hek⟩ := hends
      exact Runs.done (Or.inl (go_end ⟨Or.inr (Or.inr ha), he14.trans h14, he15.trans h15, hedf,
        kept_trans hkept hek⟩ hm' (by appR_af)))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
      refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_pure fun hφ => ?_
      obtain ⟨hmkr, hok', hvok', hva', hgr, -⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmkr hva'
      rw [e_sn, e_i, e_e] at hmkr
      rw [h14] at hva'
      have hlw : ilw x.vs (hOf t) satLbr x.st = some (s'.regs.rax.toBitVec.toNat, st') := by
        rw [il_proj_run hv heh hr1]; exact hmkr
      obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.1 hd1
      obtain ⟨ee, hee⟩ := Option.isSome_iff_exists.1 hd2
      obtain ⟨-, hXm, hdec⟩ := ConLecheX86.Link.mkProj2_spec hls.img.wf hnn hee hmkr
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (kid_facts2 hok' hdec').2.2
      have hls' := LS.OK.after_mk hls (hls.vsOK hvs0) hXm hok' hvok' hva' hgr
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells]
      xrun hk
      xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.gen, ls.ws⟩)
      · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hh32, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64, htop, hcs, hracc, hE⟩, hlw, rfl, h32, hls'⟩
      · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [appR_room _ h48 hd64, ← h14, ← h15, ht]
        xnormt
        simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
