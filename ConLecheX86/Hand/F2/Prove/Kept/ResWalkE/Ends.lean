import ConLecheX86.Hand.F2.Prove.Kept.ResWalkX
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.Prove.Kept.Ret
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- A give-up of the walk: its end. -/
theorem rw_end {n : Nat} {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (hx : a = Kraken.Labels.label! "cl_exhausted")
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (resWalkXB n).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨⟨ha, h14, h15, hdf, hkept⟩, hx⟩, hm⟩

/-- A return of the walk with the answer `b`, the R set `vis'` and the words `ws'`. -/
theorem rw_ret {n : Nat} {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool) (vis' : HSet)
    (ws' : List (BitVec 32))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : RwRes x b vis' ∧ st.regs.rax.toBitVec = (if b then 1#64 else 0#64) ∧
      ArenaOK2 { x.st with res := vis' } ws' ∧ FreshW x.st x.us ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x ws' t.regs.rsp.toBitVec ∗ R)) :
    (resWalkXB n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.Kept.leaf_ret (P := (resWalkXB n).post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept
    trivial ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b, vis', ws') (SepProp.pure_intro hφ)

end ConLecheX86.F2.Prove.Kept.Fresh.E
