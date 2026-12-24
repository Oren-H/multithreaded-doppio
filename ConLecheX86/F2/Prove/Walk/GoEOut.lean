import ConLecheX86.F2.Prove.Walk.GoECuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk.GoM

variable [XHost]

/-- **The put keeps the stage's facts**: the visit ran from the entry store to `c.st` with the result `r`. -/
theorem StOK.putE {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : GoM.St V}
    (hc : GoM.StOK x S c) (hargs : (goEC V dm dd).args x t) {r : Nat} (hrun : GoM.Run x t r c.st) {res : BitVec 32}
    (hres : res.toNat = r) : GoM.StOK x S (GoM.St.put x t c res) := by
  obtain ⟨hok, -, hAD, hkn, hk16, -, -, hdi32, hdec, hbpE, hcut, -, -, -, -, -, -, -, -, hrest⟩ := hargs
  have hd16 : t.regs.rbp.toBitVec.toNat < 2 ^ 16 := by rw [hbpE]; decide
  refine ⟨hc.ok, hc.vok, hc.vacc, hc.grow, by rw [GoM.St.put, length_wPut]; exact hc.wlen, ?_,
    GoM.stamps_put_slot hc.stamps hc.wlen _ _, hc.ext, hc.args⟩
  exact GoM.memoInv_put (GoM.args_size x ▸ Nat.le_refl _) hc.memo hc.wlen hdi32 hd16 hk16 hkn (Nat.le_of_eq hbpE)
    (by rw [hbpE]; exact hcut) hok.wf hAD hdec (fun h => (hrest.2 h).1) hres hrun hc.ok.wf hc.ext

/-- The result of a run is a 32-bit handle. -/
theorem run_lt32E {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : GoM.St V}
    (hc : GoM.StOK x S c) (hargs : (goEC V dm dd).args x t) {r : Nat} (hrun : GoM.Run x t r c.st) : r < 2 ^ 32 := by
  obtain ⟨hok, -, hAD, hkn, -, -, -, -, hdec, -, -, -, -, -, -, -, -, -⟩ := hargs
  obtain ⟨-, -, -, hr⟩ := run_specE (GoM.args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hdec hrun
  exact handle_lt32 hc.ok.wf hr

set_option maxHeartbeats 8000000 in
/-- **The region `out` of `inst_rev_go_e`**: the five pops, the memo slot written (`wPut`: key, the
generation `r13d`, the result's low half), the return; the stage `St.put` keeps the stage's facts (`StOK.put`). -/
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (r : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.out c r) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩ := hpre
  obtain ⟨hsa, -, hwW, -⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwl, hwb, -, -, -, hlim, hrsp, hr13x, -⟩ := id hargs
  simp only at hsa hwW hrsp
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [h13, show t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen from hr13x]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    lia
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr32 : r < 2 ^ 32 := run_lt32E (t := t.noMem) hc hargs hrun
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hrd : RdOK s.regs.rsp.toBitVec 48 := by
    have := StackOK.rd hstk hdd (j := 40) (n := 48) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsl := slotOf_lt (keyOf x t)
  have hAw : aWords = 2097152 := rfl
  have hKs : kSlots = 65536 := rfl
  have hJ : 2 * slotOf (keyOf x t) + 1 < c.ws.length := by
    rw [hc.wlen]; simp only [aWords, kWords, kSlots] at hsl ⊢; lia
  have hW : 16 * slotOf (keyOf x t) + 16 < 2 ^ 64 := by simp only [kSlots] at hsl; lia
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyOf x t) ∧ slotAddr x t = x.wbase + Y :=
    ⟨BitVec.ofNat 64 (16 * slotOf (keyOf x t)), by rw [BitVec.toNat_ofNat]; lia, rfl⟩
  have ho0 : (x.wbase + Y - x.wbase).toNat = 16 * slotOf (keyOf x t) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho8 : (x.wbase + Y + 8#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho12 : (x.wbase + Y + 12#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 12 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e40, e32, e24, e16, e8, e0, ← h14, ← h15, hYe]
  xrun hk
  xend
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  refine GoM.go_ret (dm := dm) (v := ra.toBitVec) hdd (St.put x t c (BitVec.setWidth 32 s.regs.rax.toBitVec)) ?_ hdf
    ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 48#64 = _
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show Run x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact StOK.putE (t := t.noMem) hc hargs hrun hres
  · have i0 : Y.toNat / 8 = 2 * slotOf (keyOf x t) := by lia
    have i8 : (Y.toNat + 8) / 8 = 2 * slotOf (keyOf x t) + 1 := by lia
    have i12 : (Y.toNat + 12) / 8 = 2 * slotOf (keyOf x t) + 1 := by lia
    have r8 : (Y.toNat + 8) % 8 = 0 := by lia
    have r12 : (Y.toNat + 12) % 8 = 4 := by lia
    rw [i0, i8, i12, r8, r12, ← e0, ← e8, ← e16, ← e24, ← e32, ← e40, h14, h15] at hm
    try rw [hlo13] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold5 (r0 := t.regs.rsp.toBitVec) (a := keyOf x t) (b := x.wbase + Y) (c := t.regs.rbx.toBitVec)
        (d := t.regs.rbp.toBitVec) (e := t.regs.r12.toBitVec) (by lia) hdd))) ?_
    simp only [cellsAt, St.put, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
