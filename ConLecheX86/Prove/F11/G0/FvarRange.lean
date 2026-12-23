import ConLecheX86.Prove.F11.G0.FvarRangeGo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.G0.FvarRange

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0 ConLecheX86.Prove.F11.G0.FvarRangeCode
  ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

variable [XHost]

/-- The memory at the call of `walk_wrap` (`rsp = S`): the callee's return cell, the area at `A`, the generation
word and the area's address word of the block `T`, the rest `M`. -/
def WrapMem (S : BitVec 64) (M : SepProp) (T A : BitVec 64) (g : BitVec 32) (a : List (BitVec 64)) : SepProp :=
  memRegion (S - 8#64) 8 ∗ (((A ↦₆₄* a) ∗ ((T + 532#64) ↦₃₂ g) ∗ ((T + 928#64) ↦₆₄ A)) ∗ M)

/-- **The call of `walk_wrap`** over `wrapC` (the state a variable): every stamp cleared, the generation 1, `rdi`
kept. -/
theorem call_wrap (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {ms : MachineData} {S T A : BitVec 64} {M : SepProp} {g : BitVec 32} {a : List (BitVec 64)}
    (htgt : ∀ m, Satisfies (WrapMem S M T A g a) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { ms with dmem := m } pr (Kraken.Labels.label! "walk_wrap").toBitVec)
    (hS : ms.regs.rsp.toBitVec = S) (hdf : ms.df = false) (hT14 : ms.regs.r14.toBitVec = T)
    (hal : S.toNat % 16 = 0) (hstk : StackAt 0 (S - 8#64))
    (hml : a.length = aWords) (hwb : A.toNat + 8 * aWords ≤ 2 ^ 64)
    (hW : WrOK A (8 * aWords)) (h532 : WrOK (T + 532#64) 4) (h928 : RdOK (T + 928#64) 8)
    (hret : ∀ ms', ms'.regs.rdi = ms.regs.rdi →
      wpS rest Q E (afterCall ms ms') (Satisfies (WrapMem S M T A 1#32 (clearStamps a)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E ms (Satisfies (WrapMem S M T A g a)) := by
  have hS8' : ms.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : ms.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  refine X86WP.wpS_callHe htgt hwrap (x := ⟨a, A, g⟩) (F := M) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  · rw [hS8, memRegion_zero, SepProp.emp_sepConj, ConLecheX86.Prove.Walk.Wrap.wrapC_pre]
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hT14]
    unfold WrapMem
    xent
  · show ms.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  · exact ⟨hml, hwb⟩
  · intro ms' hres m hm
    simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      afterCall] at hres hm
    refine hret ms' hres.2.1 m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm
    rw [hT14] at hm
    unfold WrapMem
    xsep hm
  · intro ra' a' s' hends _
    exact (hends : False).elim
  · simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hT14]; exact ⟨hW, h532, h928⟩
  · rw [hS8]; exact hstk

end ConLecheX86.Prove.F11.G0.FvarRange
