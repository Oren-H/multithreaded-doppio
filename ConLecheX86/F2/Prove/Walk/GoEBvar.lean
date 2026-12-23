import ConLecheX86.F2.Prove.Walk.GoEMk
import ConLecheX86.F2.Prove.Walk.GoMMiss
import ConLecheX86.F2.Prove.Walk.GoPLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk.GoM

/-- The last argument's index among the argument words. -/
theorem len_idx {n : Nat} (h0 : 0 < n) (hn : 4 * n < 2 ^ 64) : (BitVec.ofNat 64 (4 * n) - 4#64).toNat / 4 = n - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The last argument's cell: its offset from the first. -/
theorem top_off (top : BitVec 64) {n : Nat} (h0 : 0 < n) (ht : 4 * n ≤ top.toNat) :
    (top - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat = 4 * (n - 1) := by
  have := top.isLt
  have e : (top - BitVec.ofNat 64 (4 * n)).toNat = top.toNat - 4 * n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e4 : (top - 4#64).toNat = top.toNat - 4 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, e, e4]; omega

theorem top_in (top : BitVec 64) {n : Nat} (h0 : 0 < n) (ht : 4 * n ≤ top.toNat) :
    (top - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat + 4 ≤ 4 * n := by
  rw [top_off top h0 ht]; omega

theorem top_al (top : BitVec 64) {n : Nat} (h0 : 0 < n) (ht : 4 * n ≤ top.toNat) :
    (top - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat % 4 = 0 := by
  rw [top_off top h0 ht]; omega

variable [XHost]

omit [XHost] in
/-- A stored variable's index is below `2^16`. -/
theorem bvar_lt16 {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} (hv : st.viewE? h = some (.bvar i)) : i < 2 ^ 16 := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

set_option maxHeartbeats 2000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, i, hvi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpE, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp,
    hr13x, -⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpE hcut hrsp hsa hva
  have hc0 : GoM.StOK x t.regs.r14.toBitVec (GoM.St.init x) := StOK.initE hargs hva
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hwS := hsa'.state
  have hwB := hsa'.arena
  obtain ⟨v, hv', -, hfl, hspan⟩ := GoM.node_at hok hdec
  rw [hvi] at hv'
  cases hv'
  have hi16 := bvar_lt16 hok.wf hvi
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdiB]; exact hfl
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this
    rw [hdiB]; omega
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by omega
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1.sub dd 8 (by omega)
    rwa [BitVec.sub_add_cancel, ← hsp'] at this
  have hn0 : 0 < x.vs.length := Nat.lt_of_lt_of_le hk16.1 hkn
  have hJ4 := top_in x.top hn0 htop
  have hJ0 := top_al x.top hn0 htop
  simp only [GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp']
  xstep 4
  rw [hfl']
  generalize hN : BitVec.ofNat 64 i = N
  have hNi : N.toNat = i := by rw [← hN, BitVec.toNat_ofNat]; omega
  have hsat : satLbr = 65535 := rfl
  have hvi' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.bvar i) := by rw [hdiB]; exact hvi
  xrun hk
  ·
    have hne : i ≠ 65535 := by
      intro he
      have h1 : (N == 65535#64) = false := by assumption
      rw [show N = 65535#64 from BitVec.eq_of_toNat_eq (by rw [hNi, he]; rfl)] at h1
      exact absurd h1 (by decide)
    xend
    refine GoM.go_ret (dm := dm) (v := ra.toBitVec) hdd (GoM.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · show GoM.Run x t (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat x.st
      have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
        rw [hdiB]; simp only [BitVec.toNat_setWidth]; omega
      rw [e1]
      exact go_bvar_below hvi (by rw [hbpE]; omega)
    · rw [hsp', h14, h15] at hm
      simp only [GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have he : i = 65535 := by
      have h1 : N = 65535#64 := by assumption
      rw [← hNi, h1]; rfl
    have hJ : (BitVec.ofNat 64 (4 * x.vs.length) - 4#64).toNat / 4 = x.vs.length - 1 := len_idx hn0 (by
      have := x.top.isLt; omega)
    rw [hJ]
    have hag := GoP.args_get x.toGoArgs (i := x.vs.length - 1) (by omega)
    xend
    refine GoM.go_ret (dm := dm) (v := ra.toBitVec) hdd (GoM.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · show GoM.Run x t (BitVec.setWidth 64 (x.vs.getD (x.vs.length - 1) 0#32)).toNat x.st
      have e1 : (BitVec.setWidth 64 (x.vs.getD (x.vs.length - 1) 0#32)).toNat = (x.vs.getD (x.vs.length - 1) 0#32).toNat := by
        rw [BitVec.toNat_setWidth]; have := (x.vs.getD (x.vs.length - 1) 0#32).isLt; omega
      rw [e1]
      have hz : i - t.regs.rbp.toBitVec.toNat = 0 := by rw [hbpE]; omega
      exact go_bvar_arg hvi (by rw [hz]; exact hk16.1) hkn (GoM.args_size x ▸ Nat.le_refl _)
        (by rw [hz]; exact hag) (Or.inl hz) (by rw [hbpE]; omega)
    · rw [hsp', h14, h15] at hm
      simp only [GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
