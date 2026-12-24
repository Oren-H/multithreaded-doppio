import ConLecheX86.F2.Prove.F5.InstLiftGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (f a : Nat) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.app f a) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv⟩ := hpre
  have hls : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := hls0
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hdk := (Walk.kids_app hiok.wf hv).1
  have hw1 := (Walk.LiftGo.node_words hiok hv).2.1.1
  have hlen3 : hOf t + 3 ≤ x.img.us.length := (Go.appR_word1 hiok hls.grow hv).2.1
  have h48 : 48 ≤ dd := by lia
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨vk, hvk⟩ := view_of_isSome hdk
  have hlbr := Walk.LiftGo.range_half hiok hvk
  have hk32 := kid_facts2 hiok hdk
  have hkl32 := hk32.2.1
  have hrdi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hbx]; exact unit_val hw1 hk32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat
      0#32 >>> 16)))).toNat = x.st.lbr f := by
    rw [hrdi, Go.appR_lbrU]; exact hlbr
  have hacc2 := hacc
  obtain ⟨hwS, hwB, -, -, -⟩ := id (hacc)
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
      have hcT : lbrCut x.st f satLbr = true := edge_cut (Nat.le_refl _) (edge_ne hlbrv ‹_›)
      xcut (.appF f a (LS.ofArgs x))
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv, ?_, ?_, hls⟩
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact hk32.2.2
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hcF : lbrCut x.st f satLbr = false := edge_go (edge_eq hlbrv ‹_›)
      refine wpS_callD ?htgt (cal.edge h48) (x := (GoArgs.sub x (LS.ofArgs x))) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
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
        simp only [instLiftGoEC, GoArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact hk32.2.2, by rw [hrdi]; exact hdk, by rw [hrdi]; exact hcF, htop,
          fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo', hls.stamps, hlim48, ?_, by have := cal.room; lia⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoEC, GoArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept) hm' (by appR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := LS.ofArgs x) hw hls h48 hd64 h14 h15 hkept hsp hrdi rfl (frame_down ht)
          (fun _ hx2 _ e => back_app1 hv hiok.wf hx2 hcF e))))
      case hret =>
        intro s' _
        simp only [instLiftGoEC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
          ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hdk hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.appF f a ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv, ?_, ?_, hOK⟩
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_appF {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (f a : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv, h1, hdi32, hls⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hka := Walk.kids_app hiok.wf hv
  have hdk := isSome_ext hls.ext hka.2
  obtain ⟨-, -, hdf'⟩ := ilwE_grows' hiok.wf hvs0 hka.1 h1
  obtain ⟨hw1, hlen3, hh32'⟩ := Go.appR_word1 hiok hls.grow hv
  have h48 : 48 ≤ dd := by lia
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨vk, hvk⟩ := view_of_isSome hdk
  have hlbr := Walk.LiftGo.range_half hls.img hvk
  have hk32 := kid_facts2 hls.img hdk
  have hkl32 := hk32.2.1
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := by
    rw [hbx]; exact unit_val hw1 hk32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr a := by
    rw [hrdi, Go.appR_lbrU]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := id (StoreAcc2.of_grow hacc hls.grow)
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [appR_room _ (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      have hcT : lbrCut ls.st a satLbr = true := edge_cut (Nat.le_refl _) (edge_ne hlbrv ‹_›)
      xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv, h1, ?_, ?_, ?_, hdf', hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact hk32.2.2
      · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hcF : lbrCut ls.st a satLbr = false := edge_go (edge_eq hlbrv ‹_›)
      refine wpS_callD ?htgt (cal.edge h48) (x := (GoArgs.sub x ls)) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoEC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact hk32.2.2, by rw [hrdi]; exact hdk, by rw [hrdi]; exact hcF, htop,
          fun c hcm => isSome_ext hls.ext (hcs c hcm), hls.len, hnw, hls.memo', hls.stamps, hlim48, ?_, by have := cal.room; lia⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact appR_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept) hm' (by appR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := ls) hw hls h48 hd64 h14 h15 hkept hsp hrdi rfl (frame_down ht)
          (fun _ hx2 hw2 e => back_app2 hv hiok.wf hvs0 h1 hx2 hw2 hcF e))))
      case hret =>
        intro s' _
        simp only [instLiftGoEC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' =>
          ig_wpS_openE fun gen' => ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hdk hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv, h1, ?_, ?_, ?_, isSome_ext hX hdf', hOK⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [appR_room _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_appA {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) (.appA f a f' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hbx⟩, hv, h1, h12, h2, hdi32, hdf', hls⟩ := hpre
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  have hka := Walk.kids_app hiok.wf hv
  have hfh : f < hOf t := il_kids_lt hiok.wf hv f (by simp [Node.kids])
  have hah : a < hOf t := il_kids_lt hiok.wf hv a (by simp [Node.kids])
  obtain ⟨hwf1, hX1, -⟩ := ilwE_grows' hiok.wf hvs0 hka.1 h1
  obtain ⟨-, -, hda'⟩ := ilwE_grows' hwf1 (hvs0.mono hX1) (isSome_ext hX1 hka.2) h2
  have hrun := il_app_run hv hfh hah h1 h2
  have hf32 := (kid_facts2 hls.img hdf').2.2
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  simp only [Mem, Pushed, LSCells, ILCells]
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
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ eKey x t) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 dd) (dd - 48 - mk) ∗
        V.cells s.regs.r14.toBitVec ls.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ ls.gen.walk) ∗ Walk.Wn.NumCells s.regs.r14.toBitVec ls.gen.nst ∗
        ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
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
      refine Runs.done (Or.inl (go_end ⟨by rw [hends.1]; exact GiveUp.exhausted,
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
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, ?_, rfl, hr32,
          LS.OK.after_mk hls (hls.vsOK hvs0) hX hok' hvok' hls.vacc hgr⟩
        rw [hrun]; exact hmk
      · simp only [Mem, Pushed, LSCells, ILCells]
        rw [appR_split _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
