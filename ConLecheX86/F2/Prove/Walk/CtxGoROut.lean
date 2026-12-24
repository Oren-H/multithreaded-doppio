import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.F2.Prove.Walk.CtxGoEnds
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

omit [XHost] in
/-- The facts of the post at `ctx_go__out2`: the memo entry just written is stable at the final store. -/
theorem out_facts {V : Tables2} {x : CtxArgs V} {t : MachineData} {r : Nat} {ls : LS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hh32 : (hOf t) < 2 ^ 32) (hc : cOf t < absLim)
    (hhd : (x.st.decodeE (hOf t)).isSome) (hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (r, ls.st))
    (hr32 : r < 2 ^ 32) (hls : LS.OK x S ls) :
    let res : BitVec 32 := BitVec.ofNat 32 r
    MemoOK (ClP x.d x.vs ls.st) absWalkKind x.gen (wPut ls.ws (slotIx t) (keyOf t) x.gen res) ∧
    StampsLe x.gen (wPut ls.ws (slotIx t) (keyOf t) x.gen res) ∧
    (wPut ls.ws (slotIx t) (keyOf t) x.gen res).length = aWords ∧
    ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen (wPut ls.ws (slotIx t) (keyOf t) x.gen res) := by
  intro res
  have hs := slotOf_lt (keyOf t)
  have hj : 2 * slotIx t + 1 < ls.ws.length := by
    rw [hls.len]; unfold slotIx kslot absWalkKind; simp only [kSlots, aWords, kWords] at *; lia
  refine ⟨memo_put hls.memo hls.len (by decide) hs ?_, stamps_put hls.stamps _ hj _ _,
    by rw [length_wPut, hls.len], fun k hk hne => (hls.live k hk hne).put_ne hne hs _ _ _⟩
  intro e c he hc' hk
  have hc16 : cOf t < 2 ^ 31 := by simp only [absLim] at hc; lia
  obtain ⟨rfl, rfl⟩ := absKey_inj hh32 hc16 he hc' hk
  have hres : res.toNat = r := by simp only [res, BitVec.toNat_ofNat]; lia
  rw [hres]
  exact StableW.of_run (cl_facts x.d x.vs) hiok.wf hhd hrun (Ext.refl _) hls.img.wf

/-- **The reservation at `ctx_go__out2` as one region again**: the two pushed words below `r + 16` and the rest of
the reservation `dd` (`r` = the stack pointer at `ctx_go__out2`, i.e. the entry's `rsp - 16`). -/
theorem out_region2 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) dd =
      memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 16)) := by
  rw [top8 (q := r + 16#64) (by lia) hd, show r + 16#64 - 8#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 8#64) (D := dd - 8) (by lia) (by lia), show r + 8#64 - 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 8 - 8 = dd - 16 := by lia
  have ea : r - BitVec.ofNat 64 (dd - 8 - 8) = r + 16#64 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, e]

/-- **The three words popped at `ctx_go__out5` back into the reservation** (`r` = the stack pointer at
`ctx_go__out5`, i.e. the entry's `rsp - 40`): the rest below the two words of `ctx_go__out2` is the three popped
cells and the rest below the five words. -/
theorem out_region3 (r : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗
        memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40))) := by
  have e0 : r + 40#64 - BitVec.ofNat 64 dd = r + 24#64 - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  conv => lhs; rw [e0]
  rw [top8 (q := r + 24#64) (D := dd - 16) (by lia) (by lia), show r + 24#64 - 8#64 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 16#64) (D := dd - 16 - 8) (by lia) (by lia), show r + 16#64 - 8#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 8#64) (D := dd - 16 - 8 - 8) (by lia) (by lia), show r + 8#64 - 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 16 - 8 - 8 - 8 = dd - 40 := by lia
  have ea : r - BitVec.ofNat 64 (dd - 16 - 8 - 8 - 8) = r + 40#64 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, e]

/-- **The word popped at `ctx_go__out` back into the reservation** (`r` = the stack pointer at `ctx_go__out`, i.e.
the entry's `rsp - 24`): the rest below the two words of `ctx_go__out2` is the popped cell and the rest below the
three words. -/
theorem out_region1 (r : BitVec 64) {dd : Nat} (h24 : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 24#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion r 8 ∗ memRegion (r + 24#64 - BitVec.ofNat 64 dd) (dd - 24) := by
  have e0 : r + 24#64 - BitVec.ofNat 64 dd = r + 8#64 - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  conv => lhs; rw [e0]
  rw [top8 (q := r + 8#64) (D := dd - 16) (by lia) (by lia), show r + 8#64 - 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 16 - 8 = dd - 24 := by lia
  have ea : r - BitVec.ofNat 64 (dd - 16 - 8) = r + 24#64 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, e]

set_option maxHeartbeats 1000000 in
/-- **The region of `ctx_go__out2`**: the pops of the slot address and the key, the memo write, the return with
the contract's post. -/
theorem r_out2 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.out2 r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp, h12, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have hwA2 : WrOK x.wbase 16777216 := hwA
  have hlen2 : ls.ws.length = 2097152 := hls.len
  simp only [Mem2L, Pushed2, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hslot : 2 * slotIx t + 1 < ls.ws.length := by
    have := slotOf_lt (keyOf t)
    rw [hlen2]; unfold slotIx kslot absWalkKind; simp only [kSlots] at *; lia
  have hrcx : (slotAddr x t + 2097152#64).toNat = x.wbase.toNat + 16 * slotIx t := by
    have := slotOf_lt (keyOf t)
    rw [slotAddr, BitVec.sub_add_cancel]
    unfold slotIx kslot absWalkKind at *
    simp only [kSlots, aWords, kWords] at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  obtain ⟨ho0, ho8, ho12⟩ := slot_offs hrcx hnw (by rw [← hls.len]; exact hslot)
  generalize slotAddr x t = w at hrcx ho0 ho8 ho12 ⊢
  have e8 : w + 2097160#64 = w + 2097152#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : w + 2097164#64 = w + 2097152#64 + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho8' : (w + 2097160#64 - x.wbase).toNat = 16 * slotIx t + 8 := by rw [e8]; exact ho8
  have ho12' : (w + 2097164#64 - x.wbase).toNat = 16 * slotIx t + 12 := by rw [e12]; exact ho12
  have hwr0 : WrOK (w + 2097152#64) 8 := WrOK.within hwA2 (by lia)
  have hwr8 : WrOK (w + 2097160#64) 4 := WrOK.within hwA2 (by lia)
  have hwr12 : WrOK (w + 2097164#64) 4 := WrOK.within hwA2 (by lia)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 16) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  obtain ⟨hf1, hf2, hf3, hf4⟩ := out_facts hiok hh32 hc hhd hrun hr32 hls
  as_aux_lemma =>
    xrun hk
    xend
    have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [e8, e12] at hm
    generalize w + 2097152#64 = rc at hm ho0 ho8 ho12
    rw [hres, area_put _ _ _ _ _ _ _ ho0 ho8 ho12] at hm
    refine go_ret (by show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, out_region2 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of ls.st ls.img ls.vi _ ls.pw
        ⟨by rw [hrax]; exact hrun, hls.img, hls.vok, hls.vacc, hls.grow, hf3, hf1, hf2, hf4, hls.ptop, hls.plc⟩)))) ?_
    rw [h14, h15] at hm
    simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
    xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `ctx_go__out5`**: the pops of the caller's `r12 rbp rbx`, the jump to the cut `.out2`. -/
theorem r_out {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.out r ls) := by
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
/-- **The region of `ctx_go__out`**: the pop of the caller's `r12`, the fall-through into the cut `.out2`. -/
theorem r_outA {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.outA r ls) := by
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

end ConLecheX86.F2.Prove.Walk.CtxGo
