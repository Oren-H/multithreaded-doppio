import ConLecheX86.Prove.F5.InstLiftGoRProj
import ConLecheX86.F2.Prove.F5.InstLiftGoStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-! ## Helpers -/

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) .proj := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, sn, i, e, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩ := id hF
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hiok hvok hvacc hwl hmo hsl
  have hvsx : VsOK x.st x.vs := il_vsOK hcs
  have h48 : 48 ≤ dd := by lia
  have hmk48 : mk ≤ dd - 48 := by lia
  obtain ⟨⟨res, hh⟩, hfo, hspan, hlt32⟩ := Walk.LiftGo.node_words hiok hv
  have hfo' : u64At x.img.us (hOf t + 2) = pack sn e ∧ u64At x.img.us (hOf t + 6) = BitVec.ofNat 64 i := hfo
  have hkl := il_kids_lt hiok.wf hv
  have hsnh : @LT.lt Nat instLTNat sn (hOf t) := hkl sn (by simp [Node.kids])
  have heh : @LT.lt Nat instLTNat e (hOf t) := hkl e (by simp [Node.kids])
  obtain ⟨hdsn, hde⟩ := Walk.kids_proj hiok.wf hv
  have hi64 := projR_fits hiok.wf hv
  have hcute : lbrCut x.st e (cOf t) = false := by rw [proj_cut hiok.wf hv]; exact hcut
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hse := u64At_pack hfo'.1 (by lia) (by lia)
  have hed : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [hrdi]; exact unit_val hse.2 (by lia)
  have hj4 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hspan
    rw [hdi]; exact hspan
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by lia)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht, projR_split _ h48 hd64, ← h14, ← h15]
  xnormt
  xrun hk
  refine wpS_callD ?htgt (cal.go h48) (x := x) (F := ?F1) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
  case htgt => xtgt
  case F1 =>
    exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗
      (s.regs.rsp.toBitVec ↦₆₄ pl) ∗ R
  case hd => lia
  case hmem =>
    simp only [instLiftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ILCells, ILRange,
      StoreCells2, HotCellsApp2, HotCells]
    xnormt
    xent
  case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [instLiftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hiok, hvok, by rw [hed]; lia, by rw [hed]; exact hde, by rw [hsi]; exact Or.inl hc,
      by rw [hed, hsi]; exact hcute, htop, hcs, hwl, hnw, hmo, hsl, hlim48, ?_⟩
    intro hl
    have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    lia
  case hacc =>
    simp only [instLiftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, ⟨hwA.1, hwA.2⟩, hracc⟩
  case hstk =>
    show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
    exact projR_stk hstk h48 hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept) hm' (by projR_af)))
  case hway =>
    intro m' ra' st hw
    exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := LS.ofArgs x) hw hE h48 hd64 h14 h15 hkept (by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; bv_omega) hed (by show s.regs.rsi.toBitVec.toNat = _; rw [hsi]) (frame_mid ht)
      (fun _ hx2 _ e => back_proj hv hiok.wf hx2 hcute e))))
  case hret =>
    intro s' _
    refine ig_wpS_openE fun st1 => ig_wpS_openE fun img1 => ig_wpS_openE fun vi1 => ig_wpS_openE fun gen1 =>
      ig_wpS_openE fun ws1 => ig_wpS_pure fun hφ => ?_
    obtain ⟨hrun1, hok1, hvok1, hvacc1, hgr1, hlen1, hmemo1, hst1, hlive1⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun1 hvacc1 hlive1
    rw [hed, hsi] at hrun1
    rw [h14] at hvacc1
    obtain ⟨hwf1, hx1, hdr1⟩ := ilw_grows x.vs e _ x.st _ st1 hiok.wf hvsx hde hrun1
    have hls1 : LS.OK x t.regs.r14.toBitVec ⟨st1, img1, vi1, gen1, ws1⟩ :=
      ⟨hok1, hvok1, hvacc1, hgr1, hx1, hlen1, hmemo1, hst1, hlive1⟩
    have hwB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hgr1.len]; exact hwB
    have hj41 : s.regs.rdi.toBitVec.toNat + 8 ≤ img1.us.length := by rw [hgr1.len]; exact hj4
    have hv1 := projR_view_ext hx1 hv
    obtain ⟨-, hfo1, -, -⟩ := Walk.LiftGo.node_words hok1 hv1
    have hfo1' : u64At img1.us (hOf t + 2) = pack sn e ∧ u64At img1.us (hOf t + 6) = BitVec.ofNat 64 i := hfo1
    have he'32 := (kid_facts2 hok1 hdr1).2.2
    have hse1 := u64At_pack hfo1'.1 (by lia) (by lia)
    have hsnv : (BitVec.setWidth 64 (img1.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = sn := by
      rw [hrdi]; exact unit_val hse1.1 (by lia)
    have hiv : (u64At img1.us (s.regs.rdi.toBitVec.toNat + 6)).toNat = i := by
      rw [hrdi, hfo1'.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
    have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
        s'.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; lia
    simp only [callEntry, Reg64s.get64, Reg64s.set64, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
    xrun hk
    xcallHe (Contract.Meets.mono_room cal.proj hmk48 (by lia)) with (⟨st1, img1, vi1⟩ : MkArgs2 V)
      (frame := F2)
    case F2 =>
      exact ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ gen1.walk) ∗ Walk.Wn.NumCells s.regs.r14.toBitVec gen1.nst ∗
        ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws1) ∗
        ILRange s.regs.r14.toBitVec x.top x.cs ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗
        (s.regs.rsp.toBitVec ↦₆₄ pl) ∗ R
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ILRange,
        StoreCells2, HotCellsApp2, HotCells, sepConj_emp]
      xnormt
      xent
    case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok1, hvok1, cal.decl _ _ _ hvok1, ?_, ?_⟩
      · rw [hsnv]; exact isSomeN_ext hx1 hdsn
      · rw [hrdx]; exact hdr1
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨StoreAcc2.of_grow hacc hgr1, hvacc1, trivial⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
      exact projR_stk hstk h48 hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s2 hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (il_go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15,
        hdf', kept_trans hkept hk'⟩ hm' (by projR_af)))
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
      refine ig_wpS_openE fun st2 => ig_wpS_openE fun img2 => ig_wpS_openE fun vi2 =>
        ig_wpS_pure fun hφ2 => ?_
      obtain ⟨hmk, hok2, hvok2, hvacc2, hgr2, -⟩ := hφ2
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk hvacc2
      rw [hsnv, hiv, hrdx] at hmk
      rw [h14] at hvacc2
      have hilwE : ilwE x.vs e (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
        rw [ilwE_go hcute]; exact hrun1
      have hlw : ilw x.vs (hOf t) (cOf t) x.st = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [il_proj_run hv heh hilwE]; exact hmk
      have hx2 : Ext st1 st2 := Walk.internE_ext hok1.wf hmk
      have hls2 := LS.OK.after_mk hls1 (hls1.vsOK hvsx) hx2 hok2 hvok2 hvacc2 hgr2
      have hg := ilw_grows x.vs (hOf t) _ x.st _ st2 hiok.wf hvsx hhd hlw
      have hr32 := (kid_facts2 hok2 hg.2.2).2.2
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells, sepConj_emp]
      xrun hk
      xcut (.out s2.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, gen1, ws1⟩)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept, hal,
          hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs,
          hacc0⟩, hlw, rfl, hr32, hls2⟩
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, projR_join _ h48 hd64, ← h14, ← h15, ← hbx, ← hbp, ← h12]
        xnormt
        simp only [ILRange] at hm
        xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
