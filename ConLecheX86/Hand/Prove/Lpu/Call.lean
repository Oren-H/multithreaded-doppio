import ConLecheX86.Hand.Prove.Lpu.Out
import ConLecheX86.F2.Prove.F9.LpCall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu

variable [XHost]

/-- **The call rule of `lpu_go` / `lpu_go_set` / `lpu_go_m`.** -/
theorem wpS_callU {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {Rq : UArgs → MachineData → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (lpuQ Rq).Meets 0 f) (y : UArgs)
    (hmem : P ⊢ UCells y y.D y.dw y.ws s.regs.rsp.toBitVec ∗ F)
    (hargs : UArgsOK y (callEntry s 0).noMem) (hq : Rq y (callEntry s 0).noMem)
    (hrB : RdOK y.B (4 * y.us.length)) (hrL : RdOK (y.S + 56#64) 8)
    (hwR : WrOK y.R 260) (hwT : WrOK (y.R + tOff) (8 * tWords))
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64)),
      UPost y (afterCall s s').noMem D' dw' ws' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (UCells y D' dw' ws' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F9.Lp.callEntry_rsp' s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal16 hdf ⟨hargs, hq⟩ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (UCells y y.D y.dw y.ws (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [UCells]
    rw [hsplit]
    xent
  ·
    intro s' _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lpuQ, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨D', hh1⟩ := hh1
    obtain ⟨dw', hh1⟩ := hh1
    obtain ⟨ws', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hpost, hh1⟩ := hh1
    refine hret s' D' dw' ws' hpost mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [UCells, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg.1 hg.2 hm'
  ·
    refine ⟨hrB, hrL, hwR, hwT, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by omega)

end ConLecheX86.Hand.Prove.Lpu
