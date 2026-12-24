import ConLecheX86.F2.Prove.Walk.CtxGoROut
import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.F2.Prove.Walk.CtxGnEnds
import ConLecheX86.F2.Prove.Walk.CtxGnStep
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

open ConLecheX86.F2.Prove.Walk.CtxGo (out_region2 out_region3 out_region1)

variable [XHost]

def putPw (pw : PW) (i : Wn.Place) (key : BitVec 64) (res : BitVec 32) : PW := { pw with nst := Wn.Key.putK pw.nst i key res }

theorem out_facts {V : Tables2} {x : GnArgs V} {t : MachineData} {r : Nat} {ls : LS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hh32 : (hOf t) < 2 ^ 32) (hc : cOf t < 65534)
    (hhd : (x.st.decodeE (hOf t)).isSome) (hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (r, ls.st))
    (hls : LS.OK x S ls) {res : BitVec 32} (hres : res.toNat = r) {i : Wn.Place} (hi : Wn.IsPlace i) :
    LS.OK x S { ls with pw := putPw ls.pw i (keyOf x t) res } := by
  have hm := hls.memo
  have hp := hls.plc
  have hnum : ls.pw.nst.num = x.pw.nst.num := PW.numN hls.ptop
  have hinv := hp.inv
  rw [hm.d_, hm.vs_] at hinv
  have hc' : cOf t ≤ 65535 := by lia
  have hk : Wn.Key.KeyOf ls.pw.nst.num (keyOf x t) := by rw [keyOf, ← hnum]; exact Wn.keyP_of hh32 hc' hp.pos hp.num.num
  have hs : ClQ x.d x.vs x.opened ls.st ls.pw.nst.num (keyOf x t) res := by
    rw [keyOf, ← hnum]
    exact Wn.Key.Says.mkP hh32 hc' hp.pos hp.num.num (ClSays.of_run hc hiok.wf hhd hrun hls.img.wf hres)
  have hM := Wn.Key.Memo.put (Q := ClQ x.d x.vs x.opened ls.st ls.pw.nst.num) ⟨hp.num, rfl, hp.pos, hm.first, hinv⟩ hi hk hs
  refine { hls with memo := ⟨hm.d_, hm.vs_, ?_, ?_⟩, ptop := ?_, plc := ⟨hp.tab, hM.ok, ?_, ?_⟩ }
  · show Wn.Key.First (ClQ x.d x.vs x.opened ls.st (Wn.Key.putK ls.pw.nst i (keyOf x t) res).num) _
    rw [Wn.Key.putK_num]; exact hM.first
  · intro e
    refine hm.old ?_
    have e' : (Wn.Key.putK ls.pw.nst i (keyOf x t) res).old = (Wn.Key.putK ls.pw.nst i (keyOf x t) res).num := e
    rwa [Wn.Key.putK_num, Wn.Key.putK_old] at e'
  · refine Eq.trans ?_ hls.ptop
    show (ls.pw.top, ls.pw.d, ls.pw.vs, (Wn.Key.putK ls.pw.nst i (keyOf x t) res).num, (Wn.Key.putK ls.pw.nst i (keyOf x t) res).wk.mark) = _
    rw [Wn.Key.putK_num, Wn.Key.putK_mark]; rfl
  · show 1 ≤ (Wn.Key.putK ls.pw.nst i (keyOf x t) res).num
    rw [Wn.Key.putK_num]; exact hp.pos
  · show Wn.Key.Second (ClQ ls.pw.d ls.pw.vs x.opened ls.st (Wn.Key.putK ls.pw.nst i (keyOf x t) res).num) _
    rw [Wn.Key.putK_num, hm.d_, hm.vs_]; exact hM.second

set_option maxHeartbeats 1000000 in
theorem r_out2 {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp)
    (ra : Int64) (t : MachineData) (hpl : PlOK pl) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.out2 r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp, h12, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨i, hi, rfl⟩ := hpl
  have hwN' : WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) := by rw [h14]; exact hwA.2
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hk32.2.wacc
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by rw [BitVec.toNat_setWidth, hrax]; exact Nat.mod_eq_of_lt hr32
  have hls' := out_facts hiok hh32 hc hhd hrun hls hres hi
  simp only [Mem2L, Pushed2, LSCells, CxCells, PwCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 16) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xstep 3
    refine Wn.Key.wpS_putK (c := ls.pw.nst) (i := i) (F := ?F) (S := s.regs.r14.toBitVec) rfl hls.plc.num hi ?hcx hwN' hwK ?hF ?_
    case hcx => rfl
    case hF => xent
    xrun hk
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, out_region2 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of ls.st ls.img ls.vi ls.ws (putPw ls.pw i (keyOf x t) (BitVec.setWidth 32 s.regs.rax.toBitVec)) ls.gen ls.c48
        ⟨by rw [hrax]; exact hrun, hls'.img, hls'.vok, hls'.vacc, hls'.grow, hls'.len, hls'.memo, hls'.stamps, hls'.live, hls'.ptop, hls'.plc⟩)))) ?_
    rw [h14, h15] at hm
    simp only [CxCells, PwCells, putPw]
    xsep hm

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hrun, hrax, hr32, hls⟩ := hpre
  simp only [Mem5, Pushed5, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcut (.out2 r ls)
    · refine ⟨⟨?_, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
        hwA, hnw, hstk, hiok, hd64⟩, rfl, rfl, rfl, hrun, hrax, hr32, hls⟩
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [Mem2L, Pushed2, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [ht, out_region3 _ (by lia) hd64, ← h14, ← h15]
      xnormt
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_outA {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) (.outA r ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hrun, hrax, hr32, hls⟩ := hpre
  simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 24) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcut (.out2 r ls)
    · refine ⟨⟨?_, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
        hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp, rfl, hrun, hrax, hr32, hls⟩
      show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [Mem2L, Pushed2, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [ht, out_region1 _ (by lia) hd64, ← h14, ← h15]
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.Walk.CtxGn
