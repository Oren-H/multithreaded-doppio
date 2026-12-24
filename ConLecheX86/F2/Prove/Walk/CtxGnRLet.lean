import ConLecheX86.F2.Prove.Walk.CtxGoRLet
import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.Prove.Walk.AbsGoRLet
import ConLecheX86.F2.Prove.Walk.CtxGnStep
import ConLecheX86.F2.Prove.Walk.CtxGnBack
import ConLecheX86.F2.Prove.Walk.CtxGnRBin
import X86WP.Mech.Conseq
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode

open ConLecheX86.F2.Prove.Walk.CtxGo (clE_go clE_cut clE_old cl_leaf cl_fvar_in cl_fvar_far cl_fvar_out cl_app_run cl_lam_run cl_forallE_run cl_letE_run cl_proj_run cl_app_same cl_lam_same
  cl_forallE_same cl_letE_same cl_proj_same internE2_self)
open ConLecheX86.F2.Prove.Walk.CtxGo (clE_grows' low_lt ClP.mono)

open ConLecheX86.F2.Prove.Walk.CtxGo (letB_words letB_lo letB_bit letB_fvT letB_fvF letB_pair_eq letB_unit_eq)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_letB {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 st2 : Store)
    (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.letB ty v b ty' v' st1 st2 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12, hr3, hb32, hx1, hx2, hd1, hd2, hty32, hv32,
    hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have h48 : 48 + mk ≤ dd := by lia
  have hmk := Contract.Meets.mono_room hc.lett (d' := dd - 48) (by lia) (by lia)
  obtain ⟨-, -, -, -, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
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
  obtain ⟨hwf1, hX1, -⟩ := clE_grows' hwf hkt hr1
  obtain ⟨hwf2, hX2, -⟩ := clE_grows' hwf1 (isSome_ext hX1 hkv) hr2
  obtain ⟨-, -, hd3⟩ := clE_grows' hwf2 (isSome_ext (Ext.trans hX1 hX2) hkb) hr3
  have hk3 := kids_lt hwf hv
  simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk3
  have hstk' : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact letB_stk hstk (by lia) hd64
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img :=
    StoreAcc2.of_grow ⟨hwS, hwB, hwA', hwL, hwP⟩ hls.grow
  obtain ⟨-, hwB2, -, -, -⟩ := id hsacc
  as_aux_lemma =>
    xrun hk
    ·
      xcallHe hmk with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
            ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec)) ∗
          ((((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ ls.gen) ∗
            ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ls.ws)) ∗
            (((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) x.cw ∗ PwCells s.regs.r14.toBitVec x.lim ls.pw) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ ls.c48) ∗ R)))
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells]
        xent
      case hal => exact hal'
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [e_ty, e_v, e_b]
        exact ⟨hls.img, hls.vok, hd1, hd2, hd3⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        exact ⟨hsacc, by rw [h14]; exact hls.vacc, trivial⟩
      case hstk => exact hstk'
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
          kept_trans hkept hk'⟩ hm' ?_))
        xaf
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2]
        refine letB_wpS_open3 (fun st' img' vi' hφ => ?_)
        obtain ⟨hmk', hok', hvok', hva', hgr, -⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk' hva'
        rw [e_ty, e_v, e_b] at hmk'
        have hlw : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st') := by
          rw [cl_letE_run hv hk3.1 hk3.2.1 hk3.2.2 hc1 hr1 hr2 hr3]; exact hmk'
        obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 hd1
        obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hd2
        obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hd3
        obtain ⟨-, hXm, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hls.img.wf het hev heb hmk'
        have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
        have h32 := (kid_facts2 hok' hdec').2.2
        have hls' := LS.OK.after_mk hls hXm hok' hvok' (by rw [← h14]; exact hva') hgr
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.ws, ls.pw, ls.gen, ls.c48⟩)
        · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hlw, rfl, h32, hls'⟩
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ (by lia) hd64]
          simp only [StoreCells2, HotCellsApp2, HotCells] at hm
          xsep hm
    ·
      have e1 : u64At ls.img.us (s.regs.rbx.toBitVec.toNat + 2) = s.regs.r12.toBitVec := by assumption
      have e2 : ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
        assumption
      rw [hbx] at e1 e2
      obtain ⟨-, -, hw6, hw2, -, -⟩ := letB_words hiok hls.grow hv
      have hty0 := (kid_facts2 hiok hkt).2.2
      have hv0 := (kid_facts2 hiok hkv).2.2
      have hb0 := (kid_facts2 hiok hkb).2.2
      obtain ⟨hty_eq, hv_eq⟩ := letB_pair_eq hw2 hty0 hv0 h12 hty32 hv32 e1
      have hb_eq : s.regs.rdi.toBitVec.toNat = b := letB_unit_eq hw6 hb0 rfl hb32 e2
      rw [hty_eq] at hr1
      rw [hv_eq] at hr2
      rw [hb_eq] at hr3
      have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (hOf t, ls.st) :=
        cl_letE_same hv hk3.1 hk3.2.1 hk3.2.2 hc1 hr1 hr2 hr3 hls.img.wf hls.ext
      xcut (.out (hOf t) ls)
      · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hrun, ?_, hh32, hls⟩
        simp only [BitVec.toNat_setWidth]; lia
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ (by lia) hd64]
        xsep hm
    ·
      xcallHe hmk with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
            ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec)) ∗
          ((((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ ls.gen) ∗
            ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ls.ws)) ∗
            (((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) x.cw ∗ PwCells s.regs.r14.toBitVec x.lim ls.pw) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ ls.c48) ∗ R)))
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells]
        xent
      case hal => exact hal'
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [e_ty, e_v, e_b]
        exact ⟨hls.img, hls.vok, hd1, hd2, hd3⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        exact ⟨hsacc, by rw [h14]; exact hls.vacc, trivial⟩
      case hstk => exact hstk'
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
          kept_trans hkept hk'⟩ hm' ?_))
        xaf
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.mkLetVC, ConLecheX86.Prove.Store.mkVC2]
        refine letB_wpS_open3 (fun st' img' vi' hφ => ?_)
        obtain ⟨hmk', hok', hvok', hva', hgr, -⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk' hva'
        rw [e_ty, e_v, e_b] at hmk'
        have hlw : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st') := by
          rw [cl_letE_run hv hk3.1 hk3.2.1 hk3.2.2 hc1 hr1 hr2 hr3]; exact hmk'
        obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 hd1
        obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hd2
        obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hd3
        obtain ⟨-, hXm, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hls.img.wf het hev heb hmk'
        have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
        have h32 := (kid_facts2 hok' hdec').2.2
        have hls' := LS.OK.after_mk hls hXm hok' hvok' (by rw [← h14]; exact hva') hgr
        xrun hk
        xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.ws, ls.pw, ls.gen, ls.c48⟩)
        · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
            hwA, hnw, hstk, hiok, hd64⟩, hlw, rfl, h32, hls'⟩
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ (by lia) hd64]
          simp only [StoreCells2, HotCellsApp2, HotCells] at hm
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letV {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.letV ty v b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12, hr2, hv32, hx1, hd1, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, -, -⟩ := clE_grows' hwf hkt hr1
  obtain ⟨-, -, hdv'⟩ := clE_grows' hwf1 (isSome_ext (clE_grows' hwf hkt hr1).2.1 hkv) hr2
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hb32 := kid_facts2 hls.img hdb
  have hty32 := (kid_facts2 hls.img hd1).2.2
  obtain ⟨-, -, hw6, -, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (s.regs.r12.toBitVec ||| s.regs.rdi.toBitVec <<< 32).toNat = ty' + s.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    rw [letB_or _ _ (by lia) hv32, h12]
  have hrdi := letB_lo (j := 6) hbx hw6 hb32.2.2
  have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
    have hc' : cOf t < 2147483647 := Nat.lt_trans hcc (by decide)
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    xrun hk
    ·
      xcut (.letE ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls)
      · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hrsi, hr1, hr2, h12', hx1, hd1, hdv', hty32, hv32, hls⟩
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc2 := edge_succ hbp hcc ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65534#64 = true›
      have hc1 := edge_lim hcc
      have hlow : b < x.low.toNat := low_lt hrdi ‹BitVec.ult _ x.low = true›
      xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv',
          hty32, hv32, hls⟩
        · rw [hrdi]; exact clE_old hk32.2.low hlow
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc2 := edge_succ hbp hcc ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65534#64 = true›
      have hc1 := edge_lim hcc
      have hb : ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : fvCut ls.st b = true := letB_fvT hls.img hvb hb
      xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv',
          hty32, hv32, hls⟩
        · rw [hrdi]; exact clE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc2 := edge_succ hbp hcc ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65534#64 = true›
      have hc1 := edge_lim hcc
      have hb : (ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : fvCut ls.st b = false := letB_fvF hls.img hvb hb
      refine wpS_callGn (x := (GnArgs.sub x ls)) (F := ?FR) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case FR =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [ctxGnC, gnC, GnArgs.sub, StoreCells2, CxCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrdi]; exact hk32.2.subN hls (hk32.2.view hv) (by simp [Node.kids]) (kids_letE hk32.2.bok.wf (hk32.2.view hv)).2.2 (by rw [hrsi]; exact Nat.le_refl _)⟩, by rw [hrdi]; exact hb32.2.2,
          by rw [hrdi]; exact hdb, by rw [hrsi]; exact hc2, by rw [hrdi]; exact hcF, hls.len, hnw, hls.memo,
          hls.stamps, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hway =>
        intro m ra' st hX
        refine Runs.done (Or.inl (Or.inr (hX.up (R := R) (ra := ra) hls h13 h14 h15 (fun st1 hb => ?_) ?_)))
        · have hb' : ClBack x.d x.vs (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat (s.regs.rbp.toBitVec + 1#64).toNat ls.st st1 := hb
          rw [hrdi, hrsi] at hb'
          exact ClBack.let3 hv hwf hkt hkv (kids_lt hwf hv ty (by simp [Node.kids])) (kids_lt hwf hv v (by simp [Node.kids])) (kids_lt hwf hv b (by simp [Node.kids])) hr1 hr2 (hb'.enter hdb hcF)
        · exact bytes5 h48 hd64 ht.symm (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by show s.regs.rsp.toBitVec - 8 = _; rw [ht]; bv_omega)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun gen' => letB_openE fun ws' => letB_openE fun pw' => letB_openE fun c' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
        simp only [GnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdb hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GnArgs.sub, CxCells, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ⟨st', img', vi', ws', pw', gen', c'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12', ?_, ?_, Ext.trans hx1 hX, hX,
            isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [clE_go hcF hls.img.wf hdb hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm
set_option maxHeartbeats 4000000 in
theorem r_letT {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.letT ty v b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hty32, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨-, -, hdt'⟩ := clE_grows' hwf hkt hr1
  have hdv := isSome_ext hls.ext hkv
  obtain ⟨vv, hvv⟩ := view_of_isSome hdv
  have hv32 := kid_facts2 hls.img hdv
  have hty0 := (kid_facts2 hiok hkt).2.2
  obtain ⟨-, hw3, -, -, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hrdi := letB_lo (j := 3) hbx hw3 hv32.2.2
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hlow : v < x.low.toNat := low_lt hrdi ‹BitVec.ult _ x.low = true›
      xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, Ext.refl _, hdt', hls⟩
        · rw [hrdi]; exact clE_old hk32.2.low hlow
        · rw [hrdi]; exact hv32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : fvCut ls.st v = true := letB_fvT hls.img hvv hb
      xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, Ext.refl _, hdt', hls⟩
        · rw [hrdi]; exact clE_cut hcT
        · rw [hrdi]; exact hv32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hb : (ls.img.us.getD (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : fvCut ls.st v = false := letB_fvF hls.img hvv hb
      refine wpS_callGn (x := (GnArgs.sub x ls)) (F := ?FR) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case FR =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [ctxGnC, gnC, GnArgs.sub, StoreCells2, CxCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrdi]; exact hk32.2.subN hls (hk32.2.view hv) (by simp [Node.kids]) (kids_letE hk32.2.bok.wf (hk32.2.view hv)).2.1 (by rw [hbp]; exact Nat.le_succ _)⟩, by rw [hrdi]; exact hv32.2.2,
          by rw [hrdi]; exact hdv, by rw [hbp]; exact hcc, by rw [hrdi]; exact hcF, hls.len, hnw, hls.memo,
          hls.stamps, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [ctxGnC, gnC, GnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hway =>
        intro m ra' st hX
        refine Runs.done (Or.inl (Or.inr (hX.up (R := R) (ra := ra) hls h13 h14 h15 (fun st1 hb => ?_) ?_)))
        · have hb' : ClBack x.d x.vs (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat s.regs.rbp.toBitVec.toNat ls.st st1 := hb
          rw [hrdi, hbp] at hb'
          exact ClBack.let2 hv hwf hkt (kids_lt hwf hv ty (by simp [Node.kids])) (kids_lt hwf hv v (by simp [Node.kids])) hr1 (hb'.enter hdv hcF)
        · exact bytes5 h48 hd64 ht.symm (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by show s.regs.rsp.toBitVec - 8 = _; rw [ht]; bv_omega)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun gen' => letB_openE fun ws' => letB_openE fun pw' => letB_openE fun c' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
        simp only [GnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hbp] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdv hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GnArgs.sub, CxCells, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws', pw', gen', c'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, hX, isSome_ext hX hdt', hOK⟩
          · rw [clE_go hcF hls.img.wf hdv hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm
set_option maxHeartbeats 4000000 in
theorem r_lett {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc, hwA,
    hnw, hstk, hiok, hd64⟩ := id hF
  have h48 : 48 ≤ dd := by lia
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨vt, hvt⟩ := view_of_isSome hkt
  have ht32 := kid_facts2 hiok hkt
  have hv32 := (kid_facts2 hiok hkv).2.2
  obtain ⟨hw2, -, -, -, hlen8, hh32'⟩ := letB_words hiok (Grow2.refl _) hv
  have hrdi0 : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hj8 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hrdi0]; exact hlen8
  have hrdi := letB_lo (us := x.img.us) (j := 2) hrdi0 hw2 ht32.2.2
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
  simp only [Mem2, Pushed2, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht, rLett_split _ h48 hd64, ← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      have hlow : ty < x.low.toNat := low_lt hrdi ‹BitVec.ult _ x.low = true›
      xcut (.letT ty v b (LS.ofArgs x))
      · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept, hal,
          hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩,
          hv, ?_, ?_, hE⟩
        · rw [hrdi]; exact clE_old hk32.2.low hlow
        · rw [hrdi]; exact ht32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hb : x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 = 0#32 := by
        assumption
      rw [hrdi] at hb
      have hcT : fvCut x.st ty = true := letB_fvT hiok hvt hb
      xcut (.letT ty v b (LS.ofArgs x))
      · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept, hal,
          hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩,
          hv, ?_, ?_, hE⟩
        · rw [hrdi]; exact clE_cut hcT
        · rw [hrdi]; exact ht32.2.2
      · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hb : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hrdi] at hb
      have hcF : fvCut x.st ty = false := letB_fvF hiok hvt hb
      rw [rLett_join _ h48 hd64]
      refine wpS_callGn (x := (GnArgs.sub x (LS.ofArgs x))) (F := ?FR) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case FR =>
        exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ pl) ∗ R
      case hd => lia
      case hmem =>
        simp only [ctxGnC, gnC, GnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        xnormt
        xent
      case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ctxGnC, gnC, GnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hE.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrdi]; exact hk32.2.subN hE (hk32.2.view hv) (by simp [Node.kids]) (kids_letE hk32.2.bok.wf (hk32.2.view hv)).1 (by rw [hrsi]; exact Nat.le_succ _)⟩, by rw [hrdi]; exact ht32.2.2, by rw [hrdi]; exact hkt,
          by rw [hrsi]; exact hcc, by rw [hrdi]; exact hcF, hE.len, hnw, hE.memo, hE.stamps, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
        intro hl
        have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [ctxGnC, gnC, GnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hE.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hway =>
        intro m ra' st hX
        refine Runs.done (Or.inl (Or.inr (hX.up (R := R) (ra := ra) hE h13 h14 h15 (fun st1 hb => ?_) ?_)))
        · have hb' : ClBack x.d x.vs (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat s.regs.rsi.toBitVec.toNat x.st st1 := hb
          rw [hrdi, hrsi] at hb'
          exact ClBack.let1 hv (kids_lt hwf hv ty (by simp [Node.kids])) (hb'.enter hkt hcF)
        · exact bytes5' h48 hd64 ht.symm (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by rw [ht]; bv_omega) (by show s.regs.rsp.toBitVec - 24#64 - 8 = _; rw [ht]; bv_omega)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun gen' => letB_openE fun ws' => letB_openE fun pw' => letB_openE fun c' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
        simp only [GnArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [GnArgs.sub, LS.ofArgs] at hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hkt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [GnArgs.sub, LS.ofArgs, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letT ty v b ⟨st', img', vi', ws', pw', gen', c'⟩)
        · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept, hal,
            hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩,
            hv, ?_, ?_, hOK⟩
          · rw [clE_go hcF hE.img.wf hkt hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
          xnormt
          rw [rLett_join _ h48 hd64]
          xsep hm

end ConLecheX86.F2.Prove.Walk.CtxGn
