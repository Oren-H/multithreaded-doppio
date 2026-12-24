import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoRNotapp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

private theorem rNotapp_tag_lt (v : NodeE) : tagOf (.e v) < 256 := by
  cases v <;> simp [tagOf]

private theorem rNotapp_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (img.us.getD h 0#32).setWidth 8 = BitVec.ofNat 8 (tagOf (.e v)) := by
  obtain ⟨⟨res, hh⟩, -⟩ := node_words hok hv
  have e := ConLecheX86.F2.Prove.F5.HLB.tag32u img.us h
  have ht := hh.tag
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rNotapp_tag_lt v)]
  simp only [BitVec.toNat_setWidth] at e ⊢
  lia

private theorem rNotapp_tag_eq {v : NodeE} {n : Nat} (hn : n < 256)
    (h : BitVec.ofNat 8 (tagOf (.e v)) = BitVec.ofNat 8 n) : tagOf (.e v) = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (rNotapp_tag_lt v), Nat.mod_eq_of_lt hn] at this
  exact this

private theorem rNotapp_tag_ne {v : NodeE} {n : Nat} (_hn : n < 256)
    (h : (BitVec.ofNat 8 (tagOf (.e v)) == BitVec.ofNat 8 n) = false) : tagOf (.e v) ≠ n := by
  intro he
  rw [he] at h
  simp at h

private theorem rNotapp_v6 {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by
  cases v <;> simp_all [tagOf]

private theorem rNotapp_v7 {v : NodeE} (h : tagOf (.e v) = 7) : ∃ ty b, v = .forallE ty b := by
  cases v <;> simp_all [tagOf]

private theorem rNotapp_v8 {v : NodeE} (h : tagOf (.e v) = 8) : ∃ ty w b, v = .letE ty w b := by
  cases v <;> simp_all [tagOf]

private theorem rNotapp_v11 {v : NodeE} (h : tagOf (.e v) = 11) : ∃ sn i e, v = .proj sn i e := by
  cases v <;> simp_all [tagOf]

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_notapp {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : LnArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) .notapp := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, hal8, hlim', htag⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩ := id hF
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  rw [rNotapp_tag hiok hv] at hal8
  obtain ⟨ht1, ht5⟩ := htag v hv
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 16) (by lia)
  rw [← hsp] at hrs hws
  simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    · rename_i h6
      rw [hal8] at h6
      obtain ⟨ty, b, rfl⟩ := rNotapp_v6 (rNotapp_tag_eq (by decide) h6)
      xcut (.bin ty b)
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, Or.inl hv⟩
      · simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [ht]
        xnormt
        xsep hm
    · rename_i hn6 h7
      rw [hal8] at h7
      obtain ⟨ty, b, rfl⟩ := rNotapp_v7 (rNotapp_tag_eq (by decide) h7)
      xcut (.bin ty b)
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, Or.inr hv⟩
      · simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [ht]
        xnormt
        xsep hm
    · rename_i hn6 hn7 h8
      rw [hal8] at h8
      obtain ⟨ty, w, b, rfl⟩ := rNotapp_v8 (rNotapp_tag_eq (by decide) h8)
      xcut (.lett ty w b)
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, hv⟩
      · simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [ht]
        xnormt
        xsep hm
    · rename_i hn6 hn7 hn8 h11
      rw [hal8] at h11
      obtain ⟨sn, i, e, rfl⟩ := rNotapp_v11 (rNotapp_tag_eq (by decide) h11)
      xcut .proj
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, sn, i, e, hv⟩
      · simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [ht]
        xnormt
        xsep hm
    · rename_i hn6 hn7 hn8 hn11
      rw [hal8] at hn6 hn7 hn8 hn11
      have hlw := lw_leaf (amount := x.amount) (c := cOf t) hv ht1 ht5 (rNotapp_tag_ne (by decide) hn6)
        (rNotapp_tag_ne (by decide) hn7) (rNotapp_tag_ne (by decide) hn8) (rNotapp_tag_ne (by decide) hn11)
      xend
      have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
        rw [hdi]; simp only [BitVec.toNat_setWidth]; lia
      refine go_ret (by show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
      rw [ht, rNotapp_region2 _ (by lia) hd64]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.nst
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax]; exact hlw,
            hiok, hE.vok, hE.vacc, Grow2.refl _, hE.memo⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LnCells]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) .proj := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, sn, i, e, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩ := id hF
  have h48 : 48 ≤ dd := by lia
  obtain ⟨⟨res, hh⟩, hfo, hspan, hlt32⟩ := node_words hiok hv
  have hpg : hOf t = t.regs.rdi.toBitVec.toNat := rfl
  have hcg : cOf t = t.regs.rsi.toBitVec.toNat := rfl
  have hfo' : u64At x.img.us (hOf t + 2) = pack sn e ∧ u64At x.img.us (hOf t + 6) = BitVec.ofNat 64 i := hfo
  have hkl := kids_lt hiok.wf hv
  have hsnh : @LT.lt Nat instLTNat sn (hOf t) := hkl sn (by simp [Node.kids])
  have heh : @LT.lt Nat instLTNat e (hOf t) := hkl e (by simp [Node.kids])
  obtain ⟨hdsn, hde⟩ := kids_proj hiok.wf hv
  have hi64 := rProj_fits hiok.wf hv
  have hcute : lbrCut x.st e (cOf t) = false := by rw [proj_cut hiok.wf hv]; exact hcut
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hed : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e := by
    obtain ⟨-, hu3⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfo'.1 (by lia) (by lia)
    rw [hrdi]; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hu3 (by lia)
  have hj8 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hdi]; exact hspan
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht, rProj_split _ h48 hd64, ← h14, ← h15]
  xnormt
  xrun hk
  refine Whole.wpS_callHeW (x := (LnArgs.sub x (LS.ofArgs x))) (F := ?F1) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
  case F1 =>
    exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
  case hd => lia
  case hmem =>
    simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      LnCells, StoreCells2, HotCellsApp2, HotCells]
    xnormt
    xent
  case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hiok, hE.vok, by rw [h13]; exact hr13, ham, by rw [hed]; lia, by rw [hed]; exact hde,
      by rw [hsi]; exact hc0, by rw [hed, hsi]; exact hcute, hnw, hE.memo.self, hlim, ?_⟩
    intro hl
    have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    lia
  case hacc =>
    simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hE.vacc, hwA⟩
  case hstk =>
    show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
    exact rProj_stk hstk h48 hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
  case hway =>
    intro m' ra' st' hw
    exact Runs.done (Or.inl (Or.inr (kid_way hw hE h14 h15 (by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; bv_omega) h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := s.regs.rbx.toBitVec) (d := s.regs.rbp.toBitVec) (e := s.regs.r12.toBitVec)
      (by unfold Five; rw [ht]; xnormt; xent)
      (fun _ hl => by dsimp only [LS.ofArgs] at hl; rw [hed, hsi] at hl; exact left_proj hv heh hcute hde hl))))
  case hret =>
    intro s' hres
    refine rProj_wpS_openE fun st1 => rProj_wpS_openE fun img1 => rProj_wpS_openE fun vi1 =>
      rProj_wpS_openE fun nst1 => rProj_wpS_pure fun hφ => ?_
    simp only [LnArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hrun1, hok1, hvok1, hvacc1, hgr1, hmemo1⟩ := hφ
    rw [hed, hsi] at hrun1
    rw [h14] at hvacc1
    obtain ⟨hls1, hdr1, hx1⟩ := LS.OK.after_go hE hde hrun1 hok1 hvok1 hvacc1 hgr1 hmemo1
    have hwB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hgr1.len]; exact hwB
    have hj81 : s.regs.rdi.toBitVec.toNat + 8 ≤ img1.us.length := by rw [hgr1.len]; exact hj8
    have hv1 := rProj_view_ext hx1 hv
    obtain ⟨-, hfo1, -, -⟩ := node_words hok1 hv1
    have hfo1' : u64At img1.us (hOf t + 2) = pack sn e ∧ u64At img1.us (hOf t + 6) = BitVec.ofNat 64 i := hfo1
    have he'32 := rProj_lt32 hok1.wf hdr1
    simp only [LnArgs.sub, LS.ofArgs, callEntry, Reg64s.get64, Reg64s.set64, LnCells, StoreCells2, HotCellsApp2,
      HotCells]
    have hsnv : (BitVec.setWidth 64 (img1.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = sn := by
      obtain ⟨hu2, -⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfo1'.1 (by lia) (by lia)
      rw [hrdi]; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hu2 (by lia)
    have hiv : (u64At img1.us (s.regs.rdi.toBitVec.toNat + 6)).toNat = i := by
      rw [hrdi, hfo1'.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
    have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = s'.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; lia
    have hmk48 : mk ≤ dd - 48 := by lia
    xrun hk
    xcallHe (Contract.Meets.mono_room hc.proj hmk48 (by lia)) with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case F2 =>
      exact ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ Wn.NumCells s.regs.r14.toBitVec nst1 ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
        HotCellsApp2, HotCells, sepConj_emp]
      xnormt
      xent
    case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok1, hvok1, hc.decl _ _ _ hvok1, ?_, ?_⟩
      · rw [hsnv]; exact isSomeN_ext hx1 hdsn
      · rw [hrdx]; exact hdr1
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨StoreAcc2.of_geom hacc hgr1.len hgr1.tabs hgr1.keep, hvacc1, trivial⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
      exact rProj_stk hstk h48 hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s2 hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
        kept_trans hkept hk'⟩ hm' (by xaf)))
    case hret =>
      intro s2 hres2
      refine rProj_wpS_openE fun st2 => rProj_wpS_openE fun img2 => rProj_wpS_openE fun vi2 => rProj_wpS_pure fun hφ2 => ?_
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ2
      obtain ⟨hmk, hok2, hvok2, hvacc2, hgr2, -⟩ := hφ2
      rw [hsnv, hiv, hrdx] at hmk
      have hlwE : lwE x.amount e (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
        rw [lwE_go hcute]; exact hrun1
      have hlw : lw x.amount (hOf t) (cOf t) x.st = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [lw_proj_run hv heh hlwE]; exact hmk
      have hx2 : Ext st1 st2 := internE_ext hok1.wf hmk
      rw [h14] at hvacc2
      have hls2 := LS.OK.after_mk hls1 hx2 hok2 hvok2 hvacc2 hgr2
      have hg := lw_grows x.amount (hOf t) (cOf t) x.st _ _ hiok.wf hhd hlw
      have hr32 := rProj_lt32 hok2.wf hg.2.2
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells, sepConj_emp]
      xrun hk
      xcut (.out s2.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, nst1⟩)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept, hal, hlim1,
          hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hlw, rfl, hr32, hls2⟩
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, rProj_join _ h48 hd64, ← h14, ← h15, ← hbx, ← hbp, ← h12]
        xnormt
        xsep hm

end ConLecheX86.F2.Prove.Walk.Ln
