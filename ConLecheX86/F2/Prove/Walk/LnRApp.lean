import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoRApp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln
export ConLecheX86.F2.Prove.Walk.LiftGo (rApp_split rApp_stk rApp_sat_openE rApp_openE rApp_sat_pure rApp_pure rApp_units rApp_kid rApp_lbr2 rApp_split48)
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_appA {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.appA f a f' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, h12, h2, hdi32, hext, hdf', hls⟩ := hpre
  have hka := kids_app hiok.wf hv
  have hkl := kids_lt hiok.wf hv
  have hfh : f < hOf t := hkl f (by simp [Node.kids])
  have hah : a < hOf t := hkl a (by simp [Node.kids])
  obtain ⟨hwf1, hX1, -⟩ := lwE_grows' hiok.wf hka.1 h1
  obtain ⟨-, -, hda'⟩ := lwE_grows' hwf1 (isSome_ext hX1 hka.2) h2
  have hrun := lw_app_run hv hfh hah h1 h2
  have hf32 := (kid_facts2 hls.img hdf').2.2
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  simp only [Mem5, Pushed5, LSCells, LnCells]
  rw [rApp_split _ (D := mk) (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcallHe hc.app with (⟨ls.st, ls.img, f', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
    case F =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 dd) (dd - 48 - mk) ∗
        V.cells s.regs.r14.toBitVec ls.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        Wn.NumCells s.regs.r14.toBitVec ls.nst ∗ R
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
      exact rApp_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hex, -, h14', h15', hdf'', hk'⟩ := hends
      refine Runs.done (Or.inl (go_end ⟨hex ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf'',
        kept_trans hkept hk'⟩ hm' ?_))
      xaf
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.binC]
      refine rApp_openE fun st' => rApp_openE fun img' => rApp_pure fun hφ => ?_
      obtain ⟨hmk, hok', hgr⟩ := hφ
      simp only [afterCall] at hmk
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hdf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hda'
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hls.img.wf hef hea hmk
      have hr32 := (kid_facts2 hok' (by rw [hdec]; rfl)).2.2
      have hvok' := hc.keep.app hmk hls.img hok' hgr hls.vok
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      xrun hk
      xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.nst⟩)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, ?_, rfl, hr32, LS.OK.after_mk hls hX hok' hvok' hls.vacc hgr⟩
        rw [hrun]; exact hmk
      · simp only [Mem5, Pushed5, LSCells, LnCells]
        rw [rApp_split _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_appF {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, hdi32, hls⟩ := hpre
  have hka := kids_app hiok.wf hv
  have hda := isSome_ext hls.ext hka.2
  obtain ⟨-, -, hdf'⟩ := lwE_grows' hiok.wf hka.1 h1
  obtain ⟨va, hva⟩ := view_of_isSome hda
  have hlbr := range_half hls.img hva
  have ha32 := kid_facts2 hls.img hda
  obtain ⟨hw1, hw2, hlen3, hh32'⟩ := rApp_units hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hf32 := (kid_facts2 hiok hka.1).2.2
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := by
    rw [hbx]; exact rApp_kid hw2 ha32.2.2
  have hal32 : a < ls.img.us.length := by have := ha32.2.1; lia
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr a := by
    rw [hrdi, rApp_lbr2]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
  rw [rApp_split48 _ (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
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
      have hcT : lbrCut ls.st a (cOf t) = true := by rw [cut_iff hc0]; exact decide_eq_true hle
      xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_, Ext.refl _, hdf', hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact ha32.2.2
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
        rw [rApp_split48 _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hlt : cOf t < ls.st.lbr a := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcF : lbrCut ls.st a (cOf t) = false := by rw [cut_iff hc0]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine Whole.wpS_callHeW (x := (LnArgs.sub x ls)) (F := ?F) (by xtgt) (hc.go (by lia)) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [lnGoC, LnArgs.sub, StoreCells2, LnCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact ha32.2.2, by rw [hrdi]; exact hda,
          by rw [hbp]; exact hc0, by rw [hrdi, hbp]; exact hcF, hnw, hls.memo.self, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rApp_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (kid_way hw hls h14 h15 hsp (by lia) hd64 (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec)
          (by unfold Five; rw [ht]; xnormt; xent)
          (fun _ hl => by dsimp only at hl; rw [hrdi, hbp] at hl; exact left_app2 hiok.wf hv (kids_lt hiok.wf hv f (by simp [Node.kids])) (kids_lt hiok.wf hv a (by simp [Node.kids])) hka.1 h1 hcF hda hl))))
      case hret =>
        intro s' _
        refine rApp_openE fun st' => rApp_openE fun img' => rApp_openE fun vi' => rApp_openE fun nst' => rApp_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo'⟩ := hφ
        simp only [LnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hmemo' hgr'
        rw [hrdi, hbp] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hda hrun hok' hvok' hvacc' hgr' hmemo'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LnArgs.sub, LnCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', nst'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc0, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_, hX, isSome_ext hX hdf', hOK⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LnCells]
          rw [rApp_split48 _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.Walk.Ln
