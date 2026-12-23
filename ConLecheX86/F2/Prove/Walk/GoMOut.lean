import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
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

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

/-! ## The three stores of the put are `wPut` -/

theorem halves_eq {a b : BitVec 64} (hl : a.setWidth 32 = b.setWidth 32)
    (hh : (a >>> 32).setWidth 32 = (b >>> 32).setWidth 32) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat hl
  have h2 := congrArg BitVec.toNat hh
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1 h2
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem extract_hi (x : BitVec 64) : x.extractLsb' 32 32 = (x >>> 32).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem extract_lo (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

theorem putW0_append (x : BitVec 64) (g : BitVec 32) : putW x 0 .W32 g = x.extractLsb' 32 32 ++ g :=
  halves_eq (by rw [lo_putW0, lo32_hi_append]) (by rw [hi_putW0, hi32_hi_append, extract_hi])

theorem putW4_append (x : BitVec 64) (r : BitVec 32) : putW x 4 .W32 r = r ++ x.extractLsb' 0 32 :=
  halves_eq (by rw [lo_putW4, lo32_hi_append, extract_lo]) (by rw [hi_putW4, hi32_hi_append])

/-- The key store, then the two half stores of the slot's second word, give `wPut`. -/
theorem wPut_sets (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32) :
    let ws1 := ws.set (2 * j) key
    let ws2 := ws1.set (2 * j + 1) ((ws1.getD (2 * j + 1) 0#64).extractLsb' 32 32 ++ gen)
    ws2.set (2 * j + 1) (res ++ (ws2.getD (2 * j + 1) 0#64).extractLsb' 0 32) = wPut ws j key gen res := by
  simp only [wPut, putW0_append, putW4_append]

variable [XHost]

/-- The stage after the put of the visit's result. -/
def St.put {V : Tables2} (x : GoMArgs V) (t : MachineData) (c : St V) (res : BitVec 32) : St V :=
  { c with ws := wPut c.ws (slotOf (keyOf x t)) (keyOf x t) x.gen res }

/-- **The put keeps the stage's facts**: the visit ran from the entry store to `c.st` with the result `r`. -/
theorem StOK.put {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hargs : (goMC V dm true dd).args x t) {r : Nat} (hrun : Run x t r c.st) {res : BitVec 32}
    (hres : res.toNat = r) : StOK x S (St.put x t c res) := by
  obtain ⟨hok, -, hAD, hkn, hk16, -, -, hdi32, hdec, hsi1, hcut, -, -, -, -, -, -, -, -, hrest⟩ := hargs
  have hd16 : t.regs.rbp.toBitVec.toNat < 2 ^ 16 := by
    have : satLbr = 0xFFFF := rfl
    omega
  refine ⟨hc.ok, hc.vok, hc.vacc, hc.grow, by rw [St.put, length_wPut]; exact hc.wlen, ?_,
    stamps_put_slot hc.stamps hc.wlen _ _, hc.ext, hc.args⟩
  exact memoInv_put (args_size x ▸ Nat.le_refl _) hc.memo hc.wlen hdi32 hd16 (hk16 rfl) hkn (Nat.le_of_lt hsi1) hcut hok.wf hAD
    hdec (fun h => (hrest.2 h).1) hres hrun hc.ok.wf hc.ext

/-- The result of a run is a 32-bit handle. -/
theorem run_lt32 {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hargs : (goMC V dm true dd).args x t) {r : Nat} (hrun : Run x t r c.st) : r < 2 ^ 32 := by
  obtain ⟨hok, -, hAD, hkn, -, -, -, -, hdec, hsi1, hcut, -, -, -, -, -, -, -⟩ := hargs
  obtain ⟨-, -, -, hr⟩ := run_spec (args_size x ▸ Nat.le_refl _) hkn hsi1 hcut hok.wf hAD hdec hrun
  exact handle_lt32 hc.ok.wf hr

set_option maxHeartbeats 8000000 in
/-- **The region `out` of `inst_rev_go_m`**: the three pops, the memo slot written (`wPut`: key, the
generation `r13d`, the result's low half), the return; the stage `St.put` keeps the stage's facts (`StOK.put`). -/
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (r : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.out c r) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩ := hpre
  obtain ⟨hsa, -, hwW, -⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwl, hwb, -, -, -, hlim, hrsp, hr13x, -⟩ := id hargs
  simp only at hsa hwW hrsp
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [h13, show t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen from hr13x rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    omega
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr32 : r < 2 ^ 32 := run_lt32 (t := t.noMem) hc hargs hrun
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; bv_omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
  have hsl := slotOf_lt (keyOf x t)
  have hAw : aWords = 2097152 := rfl
  have hKs : kSlots = 65536 := rfl
  have hJ : 2 * slotOf (keyOf x t) + 1 < c.ws.length := by
    rw [hc.wlen]; simp only [aWords, kWords, kSlots] at hsl ⊢; omega
  have hW : 16 * slotOf (keyOf x t) + 16 < 2 ^ 64 := by simp only [kSlots] at hsl; omega
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyOf x t) ∧ slotAddr x t = x.wbase + Y :=
    ⟨BitVec.ofNat 64 (16 * slotOf (keyOf x t)), by rw [BitVec.toNat_ofNat]; omega, rfl⟩
  have ho0 : (x.wbase + Y - x.wbase).toNat = 16 * slotOf (keyOf x t) := by bv_omega
  have ho8 : (x.wbase + Y + 8#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 8 := by bv_omega
  have ho12 : (x.wbase + Y + 12#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 12 := by bv_omega
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e24, e16, e8, e0, ← h14, ← h15, hYe]
  xrun hk
  xend
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  refine go_ret (v := ra.toBitVec) hdd (St.put x t c (BitVec.setWidth 32 s.regs.rax.toBitVec)) ?_ hdf
    ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [e0]; bv_omega
  · show Run x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact StOK.put (t := t.noMem) hc hargs hrun hres
  · have i0 : Y.toNat / 8 = 2 * slotOf (keyOf x t) := by omega
    have i8 : (Y.toNat + 8) / 8 = 2 * slotOf (keyOf x t) + 1 := by omega
    have i12 : (Y.toNat + 12) / 8 = 2 * slotOf (keyOf x t) + 1 := by omega
    have r8 : (Y.toNat + 8) % 8 = 0 := by omega
    have r12 : (Y.toNat + 12) % 8 = 4 := by omega
    rw [i0, i8, i12, r8, r12, ← e0, ← e16, ← e8, ← e24, h14, h15] at hm
    try rw [hlo13] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold3 (r0 := t.regs.rsp.toBitVec) (a := keyOf x t) (b := x.wbase + Y) (c := t.regs.rbx.toBitVec)
        (by omega) hdd))) ?_
    simp only [cellsAt, St.put, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    xsep hm
/-! ## The region `out3` -/

/-- The binder frame's two lower words (`rbp`, `r12`) given back to the rest: the rest of the app arm's frame. -/
theorem fold53 {r0 d e : BitVec 64} {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r0 - 32#64) ↦₆₄ d) ∗ ((r0 - 40#64) ↦₆₄ e) ∗ memRegion (r0 - 40#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40) ⊢
      memRegion (r0 - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) := by
  rw [addr_sub (a := 40) h40 hd, addr_sub (a := 24) (by omega) hd]
  have h5 := room_up (r := r0) (v := e) (j := 40) (by omega) h40 hd
  have h4 := room_up (r := r0) (v := d) (j := 32) (by omega) (by omega) hd
  simp only [show (40 : Nat) - 8 = 32 from rfl, show (32 : Nat) - 8 = 24 from rfl] at h4 h5
  have e1 : (((r0 - 32#64) ↦₆₄ d) ∗ ((r0 - 40#64) ↦₆₄ e) ∗ memRegion (r0 - BitVec.ofNat 64 dd) (dd - 40)) =
      ((memRegion (r0 - BitVec.ofNat 64 dd) (dd - 40) ∗ ((r0 - 40#64) ↦₆₄ e)) ∗ ((r0 - 32#64) ↦₆₄ d)) := by ac_rfl
  rw [e1]
  exact entails_trans (sepConj_mono_left h5) h4

/-- The compound frame with `rbp` and `r12` popped is the app arm's frame. -/
theorem frame5_frame3 {r0 ra key sa bx bp r12 : BitVec 64} {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    frame5 r0 ra key sa bx bp r12 dd ⊢ frame3 r0 ra key sa bx dd := by
  simp only [frame5, frame3]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (fold53 h40 hd))))

set_option maxHeartbeats 8000000 in
/-- **The region `out3` of `inst_rev_go_m`**: `r12` and `rbp` popped (the caller's values), then the jump to `out`
with the same stage and result. -/
theorem r_out3 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (r : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.out3 c r) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only at hrsp
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hrd : RdOK s.regs.rsp.toBitVec 48 := by
    have := StackOK.rd hstk hdd (j := 40) (n := 48) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e40, e32]
  xrun hk
  xcut (.out c r)
  · exact ⟨⟨by rw [hsp]; bv_omega, rfl, rfl, h13, h14, h15, hdf, hkept⟩, hg, hax, hrun, hc⟩
  · refine Satisfies.mono (sepConj_mono_left (frame5_frame3 (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec)
      (by omega) hdd)) ?_
    simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
    rw [e40, e32]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
