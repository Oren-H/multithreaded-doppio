import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoRLet
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln
export ConLecheX86.F2.Prove.Walk.LiftGo (letB_words)
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_letB {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 st2 : Store)
    (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.letB ty v b ty' v' st1 st2 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12, hr3, hb32, hx1, hx2, hd1, hd2, hty32, hv32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have h48 : 48 + mk ≤ dd := by lia
  have hmk := Contract.Meets.mono_room hc.lett (d' := dd - 48) (by lia) (by lia)
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ (by lia) hd64]
  have e_ty : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; rw [h12]; lia
  have e_v : (s.regs.r12.toBitVec >>> 32).toNat = v' := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h12]; lia
  have e_b : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, hX1, -⟩ := lwE_grows' hwf hkt hr1
  obtain ⟨hwf2, hX2, -⟩ := lwE_grows' hwf1 (isSome_ext hX1 hkv) hr2
  obtain ⟨-, -, hd3⟩ := lwE_grows' hwf2 (isSome_ext (Ext.trans hX1 hX2) hkb) hr3
  have hstk' : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact letB_stk hstk (by lia) hd64
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    exact StoreAcc2.of_grow ⟨hwS, hwB, hwA', hwL, hwP⟩ hls.grow
  as_aux_lemma =>
    xrun hk
    xcallHe hmk with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := Fc)
    case Fc =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec)) ∗
        ((((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ Wn.NumCells s.regs.r14.toBitVec ls.nst) ∗ R))
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, StoreCells2, HotCellsApp2, HotCells]
      xent
    case hal => exact hal'
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [e_ty, e_v, e_b]
      exact ⟨hls.img, hls.vok, hd1, hd2, hd3⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨hsacc, by rw [h14]; exact hls.vacc, trivial⟩
    case hstk => exact hstk'
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, he14, he15, hedf, hek⟩ := hends
      exact Runs.done (Or.inl (go_end ⟨Or.inr (Or.inr ha), he14.trans h14, he15.trans h15, hedf, kept_trans hkept hek⟩
        (letB_any3 hm') (SepProp.entails_refl _)))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
      refine letB_wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk hva'
      rw [e_ty, e_v, e_b] at hmk
      have hk3 := kids_lt hwf hv
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk3
      have hlw : lw x.amount (hOf t) (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st') := by
        rw [lw_letE_run hv hk3.1 hk3.2.1 hk3.2.2 hcc hr1 hr2 hr3]; exact hmk
      obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 hd1
      obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hd2
      obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hd3
      obtain ⟨-, hXm, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hls.img.wf het hev heb hmk
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (kid_facts2 hok' hdec').2.2
      have hls' := LS.OK.after_mk hls hXm hok' hvok' (by rw [← h14]; exact hva') hgr
      xrun hk
      xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.nst⟩)
      · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64⟩, hlw, rfl, h32, hls'⟩
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ (by lia) hd64]
        simp only [StoreCells2, HotCellsApp2, HotCells] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letV {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.letV ty v b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12, hr2, hv32, hx1, hd1, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, -, -⟩ := lwE_grows' hwf hkt hr1
  obtain ⟨-, -, hdv'⟩ := lwE_grows' hwf1 (isSome_ext (lwE_grows' hwf hkt hr1).2.1 hkv) hr2
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hlbr := range_half hls.img hvb
  have hb32 := kid_facts2 hls.img hdb
  have hty32 := (kid_facts2 hls.img hd1).2.2
  obtain ⟨-, -, hw6, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (s.regs.r12.toBitVec ||| s.regs.rdi.toBitVec <<< 32).toNat = ty' + s.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    rw [letB_or _ _ (by lia) hv32, h12]
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b := by
    rw [hbx]; exact unit_val hw6 hb32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr b := by
    rw [hrdi, rng64u]; exact hlbr
  have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
    have hc' : cOf t < 65535 := hcc
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) (by rw [hrdi]; have h1 := hb32.2.1; lia)
    xrun hk
    ·
      have hcE := edge_depth hbp hcc ‹_›
      xcut (.lettE ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls)
      · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hcE, hr1, hr2, h12', hx1, hd1, hdv', hty32, hv32, hls⟩
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc1 : cOf t + 1 < satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hrsi] at h
        exact h
      have hle : ls.st.lbr b ≤ cOf t + 1 := by
        have h := ‹(s.regs.rbp.toBitVec + 1#64).ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut ls.st b (cOf t + 1) = true := by rw [cut_iff hc1]; exact decide_eq_true hle
      xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv', hty32, hv32,
          hls⟩
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc1 : cOf t + 1 < satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hrsi] at h
        exact h
      have hlt : cOf t + 1 < ls.st.lbr b := by
        have h := ‹(s.regs.rbp.toBitVec + 1#64).ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut ls.st b (cOf t + 1) = false := by
        rw [cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine Whole.wpS_callHeW (x := (LnArgs.sub x ls)) (F := ?Fc) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case Fc =>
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
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact hb32.2.2, by rw [hrdi]; exact hdb,
          by rw [hrsi]; exact hc1, by rw [hrdi, hrsi]; exact hcF, hnw, hls.memo.self, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (kid_way hw hls h14 h15 hsp h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec)
          (by unfold Five; rw [ht]; xnormt; xent)
          (fun _ hl => by dsimp only at hl; rw [hrdi, hrsi] at hl; exact left_let3 hwf hv (kids_lt hiok.wf hv ty (by simp [Node.kids])) (kids_lt hiok.wf hv v (by simp [Node.kids])) (kids_lt hiok.wf hv b (by simp [Node.kids])) hcc hkt hr1 (isSome_ext (lwE_grows' hwf hkt hr1).2.1 hkv) hr2 hcF hdb hl))))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun nst' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo'⟩ := hφ
        simp only [LnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdb hrun hok' hvok' hvacc' hgr' hmemo'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LnArgs.sub, LnCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ⟨st', img', vi', nst'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12', ?_, ?_, Ext.trans hx1 hX, hX,
            isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LnCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_lettE {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.lettE ty v b ty' v' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hcE, hr1, hr2, h12, hx1, hd1, hd2, hty32, hv32, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨-, -, hkb⟩ := kids_letE hwf hv
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hlbr := range_half hls.img hvb
  have hl16 : ls.st.lbr b < 2 ^ 16 := by
    rw [← hlbr]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  have hb32 := kid_facts2 hls.img hdb
  obtain ⟨-, -, hw6, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b := by
    rw [hbx]; exact unit_val hw6 hb32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr b := by
    rw [hrdi, rng64u]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) (by rw [hrdi]; have h1 := hb32.2.1; lia)
    xrun hk
    ·
      have hcT := edge_cut hl16 (edge_known hlbrv ‹_›)
      xcut (.letB ty v b ty' v' st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12, ?_, ?_, hx1, Ext.refl _, hd1, hd2, hty32, hv32, hls⟩
        · rw [hrdi, hcE]; exact lwE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      refine Whole.wpS_callHeW (x := (⟨ls.st, ls.img, x.amount, ls.nst, x.pl, x.lim⟩ : LnEArgs)) (F := ?Fc) (by xtgt) (hc.edge h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ R
      case hd => lia
      case hmem =>
        simp only [lnGoEC, StoreCells2, LnCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [lnGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, by rw [hrdi]; exact hb32.2.2, by rw [hrdi]; exact hdb, hnw, hls.memo.self,
          by have := hc.room; lia, ?_, by have := hc.room; lia⟩
        intro _
        have hrm := hc.room
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (edge_way hw hls h14 h15 hsp h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec)
          (by unfold Five; rw [ht, ← h14]; xnormt; xent)
          (have hk := kids_letE hwf hv; left_let_at hwf hv (kids_lt hiok.wf hv ty (by simp [Node.kids])) (kids_lt hiok.wf hv v (by simp [Node.kids])) (kids_lt hiok.wf hv b (by simp [Node.kids])) hk.1 hr1 (isSome_ext (lwE_grows' hwf hk.1 hr1).2.1 hk.2.1) hr2))))
      case hret =>
        intro s' _
        simp only [lnGoEC]
        refine letB_openE fun nst' => letB_pure fun hφ => ?_
        obtain ⟨hrax, hstable, hmemo'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrax hstable
        rw [hrdi] at hstable
        have hOK := LS.OK.after_edge hls hmemo'
        have hrb : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = b := by
          rw [hrax]
          have h := hrdi
          have hb := hb32.2.2
          simp only [BitVec.toNat_setWidth] at h ⊢
          lia
        simp only [LnCells, StoreCells2, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' v' st1 ls.st ⟨ls.st, ls.img, ls.vi, nst'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12, ?_, ?_, hx1, Ext.refl _, hd1, hd2, hty32, hv32, hOK⟩
          · rw [hrb, hcE]; exact lwE_edge (fun _ => hstable)
          · rw [hrb]; exact hb32.2.2
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.letT ty v b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hty32, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨-, -, hdt'⟩ := lwE_grows' hwf hkt hr1
  have hdv := isSome_ext hls.ext hkv
  obtain ⟨vv, hvv⟩ := view_of_isSome hdv
  have hlbr := range_half hls.img hvv
  have hv32 := kid_facts2 hls.img hdv
  obtain ⟨-, hw3, -, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v := by
    rw [hbx]; exact unit_val hw3 hv32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr v := by
    rw [hrdi, rng64u]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) (by rw [hrdi]; have h1 := hv32.2.1; lia)
    xrun hk
    ·
      have hle : ls.st.lbr v ≤ cOf t := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcT : lbrCut ls.st v (cOf t) = true := by rw [cut_iff hcc]; exact decide_eq_true hle
      xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, Ext.refl _, hdt', hls⟩
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact hv32.2.2
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hlt : cOf t < ls.st.lbr v := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcF : lbrCut ls.st v (cOf t) = false := by
        rw [cut_iff hcc]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine Whole.wpS_callHeW (x := (LnArgs.sub x ls)) (F := ?Fc) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case Fc =>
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
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact hv32.2.2, by rw [hrdi]; exact hdv,
          by rw [hbp]; exact hcc, by rw [hrdi, hbp]; exact hcF, hnw, hls.memo.self, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [lnGoC, LnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (kid_way hw hls h14 h15 hsp h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec)
          (by unfold Five; rw [ht]; xnormt; xent)
          (fun _ hl => by dsimp only at hl; rw [hrdi, hbp] at hl; exact left_let2 hwf hv (kids_lt hiok.wf hv ty (by simp [Node.kids])) (kids_lt hiok.wf hv v (by simp [Node.kids])) (kids_lt hiok.wf hv b (by simp [Node.kids])) hkt hr1 hcF hdv hl))))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun nst' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo'⟩ := hφ
        simp only [LnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hmemo' hgr'
        rw [hrdi, hbp] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdv hrun hok' hvok' hvacc' hgr' hmemo'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LnArgs.sub, LnCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', nst'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, hX, isSome_ext hX hdt', hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LnCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_lett {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩ := id hF
  have h48 : 48 ≤ dd := by lia
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨vt, hvt⟩ := view_of_isSome hkt
  have hlbr := range_half hiok hvt
  have ht32 := kid_facts2 hiok hkt
  obtain ⟨hw2, -, -, hlen8, hh32'⟩ := letB_words hiok (Grow2.refl _) hv
  have hrdi0 : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hj8 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hrdi0]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = ty := by
    rw [hrdi0]; exact unit_val hw2 ht32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
      0#32 >>> 16)))).toNat = x.st.lbr ty := by
    rw [hrdi, rng64u]; exact hlbr
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have htl := ht32.2.1
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht, rLett_split _ h48 hd64, ← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xstep 6
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) (by rw [hrdi]; lia)
    xrun hk
    ·
      have hle : x.st.lbr ty ≤ cOf t := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut x.st ty (cOf t) = true := by rw [cut_iff hcc]; exact decide_eq_true hle
      xcut (.letT ty v b (LS.ofArgs x))
      · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept, hal,
          hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩, hv, ?_,
          ?_, hE⟩
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact ht32.2.2
      · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hlt : cOf t < x.st.lbr ty := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut x.st ty (cOf t) = false := by
        rw [cut_iff hcc]; exact decide_eq_false (Nat.not_le.mpr hlt)
      rw [rLett_join _ h48 hd64]
      refine Whole.wpS_callHeW (x := (LnArgs.sub x (LS.ofArgs x))) (F := ?Fc) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case Fc =>
        exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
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
        refine ⟨hiok, hE.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact ht32.2.2, by rw [hrdi]; exact hkt,
          by rw [hrsi]; exact hcc, by rw [hrdi, hrsi]; exact hcF, hnw, hE.memo.self, hlim, ?_⟩
        intro hl
        have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hE.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' hw
        exact Runs.done (Or.inl (Or.inr (kid_way hw hE h14 h15 (by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; bv_omega) h48 hd64 (a := keyOf x t) (b := slotAddr x t) (c := s.regs.rbx.toBitVec) (d := s.regs.rbp.toBitVec) (e := s.regs.r12.toBitVec)
          (by unfold Five; rw [ht]; xnormt; xent)
          (fun _ hl => by dsimp only [LS.ofArgs] at hl; rw [hrdi, hrsi] at hl; exact left_let1 hv (kids_lt hiok.wf hv ty (by simp [Node.kids])) (kids_lt hiok.wf hv v (by simp [Node.kids])) (kids_lt hiok.wf hv b (by simp [Node.kids])) hcF hkt hl))))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun nst' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo'⟩ := hφ
        simp only [LnArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [LnArgs.sub, LS.ofArgs] at hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hkt hrun hok' hvok' hvacc' hgr' hmemo'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LnArgs.sub, LS.ofArgs, LnCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.letT ty v b ⟨st', img', vi', nst'⟩)
        · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept, hal,
            hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩, hv,
            ?_, ?_, hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
          xnormt
          rw [rLett_join _ h48 hd64]
          xsep hm

end ConLecheX86.F2.Prove.Walk.Ln
