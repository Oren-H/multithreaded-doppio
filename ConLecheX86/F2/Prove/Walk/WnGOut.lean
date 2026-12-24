import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (IsPlace NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (fold3 frame3 frame5 frame5_frame3)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

/-! ## The three stores of the put are `wPut` -/

variable [XHost]

/-- The result of a run is a 32-bit handle. -/
theorem run_lt32 {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hargs : (goMC V dm true dd).args x t) {r : Nat} (hrun : Run x t r c.st) : r < 2 ^ 32 := by
  obtain ⟨hok, -, hAD, hkn, -, -, -, -, hdec, hsi1, hcut, -, -, -, -, -, -, -⟩ := hargs
  obtain ⟨-, -, -, hr⟩ := run_spec (args_size x ▸ Nat.le_refl _) hkn hsi1 hcut hok.wf hAD hdec hrun
  exact handle_lt32 hc.ok.wf hr

set_option maxHeartbeats 8000000 in
/-- The stage after the put of the visit's result. -/
def St.put {V : Tables2} (x : GoMArgs V) (t : MachineData) (c : St V) (res : BitVec 32) : St V :=
  { c with ws := c.ws.put x.pl t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat res }

/-- **The put keeps the stage's facts**: the visit ran from the entry store to `c.st` with the result `r`. -/
theorem StOK.put {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hpl : IsPlace x.pl) (hargs : (goMC V dm true dd).args x t) {r : Nat} (hrun : Run x t r c.st) {res : BitVec 32}
    (hres : res.toNat = r) : StOK x S (St.put x t c res) := by
  obtain ⟨hok, -, hAD, hkn, -, -, -, hdi32, hdec, hsi1, hcut, -, -, -, -, -, -, -, -, hfit, -⟩ := hargs
  have hrun' : instRevGoF2 memoNever x.args x.vs.length x.vs.length t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat { st := x.st } =
      some (r, { st := c.st }) := by
    rw [← run_whole (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hdec hfit]; exact hrun
  exact ⟨hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen,
    memoInv_put (args_size x ▸ Nat.le_refl _) hc.memo hpl hdi32 hsi1 hcut hok.wf hAD hdec (Bnd.mono (Nat.add_le_add_left hfit.2.1 _) hfit.1)
      hres hrun' hc.ok.wf hc.ext, hc.stamps, hc.ext, hc.args⟩

omit [XHost] in
theorem markLaw_st {V : Tables2} {mark lim : BitVec 64} {x : GoMArgs V} {t : MachineData} {c : St V} {res : BitVec 32} :
    MarkLaw mark lim (St.put x t c res).ws = MarkLaw mark lim c.ws := markLaw_put ..

/-- The table behind the two stores. -/
theorem put_wn {V : Tables2} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V} (_ : StOK x S c) (res : BitVec 32) :
    (St.put x t c res).ws.nst = c.ws.nst.put x.pl t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat res := rfl

set_option maxHeartbeats 8000000 in
/-- **The region `out` of `inst_rev_go_n`**: the three pops, the place written (the key, the result), the return. -/
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hpl : IsPlace x.pl) (c : St V) (r : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.out c r) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩ := hpre
  obtain ⟨hsa, -, -, -, hwT, hwK⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -, -⟩ := id hargs
  simp only at hsa hwT hwK hrsp
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr32 : r < 2 ^ 32 := run_lt32 (t := t.noMem) hc hargs hrun
  replace hwT : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  replace hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwK
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  have hpw := put_wn (t := t) hc (BitVec.setWidth 32 s.regs.rax.toBitVec)
  simp only [frame3, cellsAt, WalkCellsM, WalkCells]
  rw [e24, e16, e8, e0, ← h14, ← h15]
  xstep 4
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nput (c := c.ws.nst) (i := x.pl) (e := t.regs.rdi.toBitVec.toNat) (d := t.regs.rbp.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hc.memo.1 hpl ?hcx ?hdx hwT hwK ?hF ?_
  case hcx => rfl
  case hdx => show keyOf x t = _; rw [hc.memo.2.1]
  case hF => simp only [OldPart]; xent
  xrun hk
  xend
  refine go_ret (v := ra.toBitVec) hdd (St.put x t c (BitVec.setWidth 32 s.regs.rax.toBitVec)) ?_ hdf
    ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show Run x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact StOK.put (t := t.noMem) hc hpl hargs hrun hres
  · rw [← e0, ← e16, ← e8, ← e24, h14, h15] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold3 (r0 := t.regs.rsp.toBitVec) (a := keyOf x t) (b := slotAddr x t) (c := t.regs.rbx.toBitVec) (by lia) hdd))) ?_
    simp only [cellsAt, WalkCellsM, WalkCells, OldPart, hpw]
    simp only [markLaw_st]
    simp only [St.put, MemN.put]
    xsep hm

/-! ## The region `out3` -/

set_option maxHeartbeats 8000000 in
/-- **The region `out3` of `inst_rev_go_n`**: `r12` and `rbp` popped (the caller's values), then the jump to `out`
with the same stage and result. -/
theorem r_out3 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (r : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.out3 c r) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only at hrsp
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hrd : RdOK s.regs.rsp.toBitVec 48 := by
    have := StackOK.rd hstk hdd (j := 40) (n := 48) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e40, e32]
  xrun hk
  xcut (.out c r)
  · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl, rfl, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩
  · refine Satisfies.mono (sepConj_mono_left (frame5_frame3 (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec)
      (by lia) hdd)) ?_
    simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
    rw [e40, e32]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN
