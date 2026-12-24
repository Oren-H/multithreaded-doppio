import ConLecheX86.F2.Prove.Walk.LiftGoECuts
import ConLecheX86.F2.Prove.Walk.LiftGoROut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

/-- **The slot written at the exit**: the answer "the node itself" for the key `e | satLbr << 32`. -/
theorem WOK.put {x : LiftEArgs} {t : MachineData} {ws : List (BitVec 64)} (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hself : Self x t) (hw : WOK x ws) :
    WOK x (wPut ws (slotE t) (keyE t) x.gen (BitVec.ofNat 32 (ConLecheX86.Prove.Walk.LiftGo.hOf t))) := by
  have hs := slotOf_lt (keyE t)
  have hj : 2 * slotE t + 1 < ws.length := by
    rw [hw.len]; unfold slotE kslot liftKind; simp only [kSlots, aWords, kWords] at *; lia
  have hh32 : ConLecheX86.Prove.Walk.LiftGo.hOf t < 2 ^ 32 := h32
  refine ⟨by rw [length_wPut, hw.len], memo_put hw.memo hw.len (by decide) hs ?_, stamps_put hw.stamps _ hj _ _,
    fun k hk hne => (hw.live k hk hne).put_ne hne hs _ _ _⟩
  intro e c he hc' hk
  obtain ⟨rfl, rfl⟩ := liftKey_inj hh32 (by decide : satLbr < 2 ^ 16) he hc' hk
  have hres : (BitVec.ofNat 32 (ConLecheX86.Prove.Walk.LiftGo.hOf t)).toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by
    simp only [BitVec.toNat_ofNat]; lia
  rw [hres]
  exact hself

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__out`**: the pops, the memo's put, the return. -/
theorem r_out {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hx : Ctx dd x t) (ws : List (BitVec 64)) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.out ws) := by
  xenter hk
  obtain ⟨h3, hself, hw⟩ := hpre
  obtain ⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hge, hbx⟩ := h3
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hx.acc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have hdd := hx.room hge
  have hlim := hx.lim
  have hd64 := hx.d64
  have hnw := hx.nw
  have hwA2 : WrOK x.wbase 16777216 := hx.wr
  have hlen2 : ws.length = 2097152 := hw.len
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hslot : 2 * slotE t + 1 < ws.length := by
    have := slotOf_lt (keyE t)
    rw [hlen2]; unfold slotE kslot liftKind; simp only [kSlots] at *; lia
  have hrcx : (addrE x t).toNat + 3145728 = x.wbase.toNat + 16 * slotE t := by
    have := slotOf_lt (keyE t)
    unfold addrE slotE kslot liftKind at *
    simp only [kSlots, aWords, kWords] at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  obtain ⟨A0, hA0e⟩ : ∃ A0, addrE x t + 3145728#64 = A0 := ⟨_, rfl⟩
  have hAc : addrE x t = A0 - 3145728#64 := by rw [← hA0e, BitVec.add_sub_cancel]
  have hb : x.wbase.toNat + 16 * slotE t < 2 ^ 64 := by
    have h2 := hslot
    have h3 := hnw
    rw [hw.len] at h2
    simp only [ConLecheX86.Prove.Walk.aWords, ConLecheX86.Prove.Walk.kWords] at h2 h3
    lia
  have hrA0 : A0.toNat = x.wbase.toNat + 16 * slotE t := by
    rw [← hA0e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3145728 < 2 ^ 64), hrcx,
      Nat.mod_eq_of_lt hb]
  obtain ⟨ho0, ho8, ho12⟩ := slot_offs hrA0 hnw (by rw [← hw.len]; exact hslot)
  have hj2 : 16 * slotE t + 16 ≤ 16777216 := by
    have h2 := hslot
    rw [hw.len] at h2
    lia
  have hwr0 : WrOK A0 8 := WrOK.within hwA2 (by rw [ho0]; lia)
  have hwr8 : WrOK (A0 + 8#64) 4 := WrOK.within hwA2 (by rw [ho8]; lia)
  have hwr12 : WrOK (A0 + 12#64) 4 := WrOK.within hwA2 (by rw [ho12]; lia)
  clear hj2
  rw [hAc]
  clear hAc hA0e hrcx hrA0 hb
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hx.stk (n := 24) (by lia)
  have e24 : t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e24] at hrs hws
  have hput := WOK.put hx.h32 hself hw
  rw [ht]
  xnormt
  as_aux_lemma =>
    xrun hk
    xend
    have hh32 : ConLecheX86.Prove.Walk.LiftGo.hOf t < 2 ^ 32 := hx.h32
    have hbx' : s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [hbx]
    have hres : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 (ConLecheX86.Prove.Walk.LiftGo.hOf t) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbx']
    rw [hres, area_put_at _ _ _ _ _ _ _ _ _ ho0 ho8 ho12] at hm
    refine e_ret (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_ hself hput ?_
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      rw [hbx']
      show _ = ConLecheX86.Prove.Walk.LiftGo.hOf t
      lia
    · rw [ht, room3 _ (by lia) hd64]
      rw [h14, h15] at hm
      simp only [Cells, StoreCells2, HotCellsApp2, HotCells, LiftCells]
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGoE
