import ConLecheX86.F2.Prove.Walk.GoEMk
import ConLecheX86.F2.Prove.Walk.GoMMiss
import ConLecheX86.F2.Store.WordsAt2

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

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp,
    hr13x, hrest⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hr13 : s.regs.r13.toBitVec = BitVec.setWidth 64 x.gen := by rw [h13]; exact hr13x
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [hr13]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    omega
  have hc0 : StOK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Walk.GoM.St.init x) := StOK.initE hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hwW' : WrOK x.wbase 16777216 := hwW
  have hwl' : x.ws.length = 2097152 := hwl
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hok hdec
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  rw [← hdi] at hdec hv htg hfl hspan hdi32
  have hbpE : t.regs.rbp.toBitVec.toNat = satLbr := hsi1
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have := units_pos' v; (try simp only [Handle] at hspan); omega
  have hsi16 : s.regs.rbp.toBitVec.toNat < 2 ^ 16 := by rw [hsi, hbpE]; decide
  have hk16' : KOK x.vs.length x.k := hk16
  have hbpN : BitVec.ofNat 64 satLbr = s.regs.rbp.toBitVec := by
    rw [hsi, ← hbpE, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hkey : x.c48 ||| s.regs.rdi.toBitVec = keyOf x t := by
    rw [hc48, kd48, k48, hbpN, key_regs3 rfl rfl hdi32 hsi16, hdi, hsi]
  simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp']
  xrun hk
  ·
    have hb1 : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = 1#8 := by assumption
    obtain ⟨i, hvi⟩ := GoM.miss_bvar_of_byte hok hdec hb1
    xcut .bvar
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, i, by rw [← hdi]; exact hvi⟩
    · rw [hsp', h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  have hnb : ∀ i, x.st.viewE? t.regs.rdi.toBitVec.toNat ≠ some (.bvar i) := by
    intro i hvi
    have hb1 : ((x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 == 1#8) = false := by assumption
    rw [← hdi, hv] at hvi
    obtain rfl := Option.some.inj hvi
    rw [sw8] at htg
    rw [htg] at hb1
    simp [tagOf] at hb1
  rw [hkey]
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyOf x t) ∧
      (11400714819323198485#64 * keyOf x t) >>> 44 &&& 18446744073709551600#64 = Y :=
    ⟨_, slot_off _, rfl⟩
  rw [hYe]
  have hj16 : slotOf (keyOf x t) < 2 ^ 16 := slotOf_lt _
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1.sub dd 8 (by omega)
    rwa [BitVec.sub_add_cancel, ← hsp'] at this
  have hcx : x.wbase + Y = slotAddr x t :=
    congrArg (x.wbase + ·) (BitVec.eq_of_toNat_eq (by rw [hY, BitVec.toNat_ofNat]; omega))
  xrun hk
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, rfl, hcx, hnb⟩
    · rw [hsp', h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, rfl, hcx, hnb⟩
    · rw [hsp', h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    rename_i hke hge
    try rw [hlo13] at hge
    have hkw : wKey x.ws (slotOf (keyOf x t)) = keyOf x t := by
      unfold wKey; rw [show 2 * slotOf (keyOf x t) = Y.toNat / 8 by omega]; exact hke
    have hgw : wGen x.ws (slotOf (keyOf x t)) = x.gen := by
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := by
        have := Y.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      unfold wGen
      first
      | (rw [show 2 * slotOf (keyOf x t) + 1 = (Y.toNat + 8) / 8 by omega]
         rw [show (Y.toNat + 8) % 8 = 0 by omega, Nat.mul_zero, BitVec.ushiftRight_zero] at hge
         exact hge)
      | (rw [show 2 * slotOf (keyOf x t) + 1 = (Y + 8#64).toNat / 8 by omega]; exact hge)
    have hst := memo_hit_stable (hmi2) (hdi ▸ hdec) (fun h => (hrest.2 h).1) (hdi ▸ hdi32) (hsi ▸ hsi16) hk16' hkw hgw
    have hres : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.ws.getD ((Y.toNat + 12) / 8) 0#64 >>> (8 * ((Y.toNat + 12) % 8))))).toNat =
        (wRes x.ws (slotOf (keyOf x t))).toNat := by
      rw [show (Y.toNat + 12) / 8 = 2 * slotOf (keyOf x t) + 1 by omega, show (Y.toNat + 12) % 8 = 4 by omega]
      unfold wRes
      simp only [BitVec.toNat_setWidth, Nat.reduceMul]
      omega
    xend
    refine GoM.go_ret (dm := dm) (v := ra.toBitVec) hdd (ConLecheX86.F2.Prove.Walk.GoM.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · rw [show _ = _ from hres]
      exact hst
    · rw [hsp', h14, h15] at hm
      simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
