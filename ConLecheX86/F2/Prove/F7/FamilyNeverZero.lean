import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.Prove.F7.FormerSortLoop
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.FnzBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.FamilyNeverZero

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FamilyNeverZero
open_if_ns ConLecheX86.Prove.F7.FamilyNeverZero
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any)

/-! ## A found CREC as four cells -/

/-! ## An L_LIST node of the store -/

/-! ## The bit test `testl $131072, 0(%rdi)`: bit 17 of the CREC's word 0 -/

/-! ## The two outcomes of `rmCX` -/

section OutX

variable [XHost] (V : KView)

/-- A give-up of a function in the form `rmCX` (`rmC.out_end` through `rmCX.outcome_eq`). -/
theorem outX_end {α β : Type} {sig : KSig α β} {xi : α → KImg V → Prop} {m : α → EnvV → Bool → RM β}
    {n : Nat} {a : KArgs V α} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ F) :
    (rmCX V sig xi m n).Outcome 0 a F ra t ⟨st, pc⟩ := by
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]; exact ConLecheX86.F2.Prove.F7.rmC.out_end V ha h14 h15 hdf hkept hm

/-- A callee's give-up is the function's (`rmC.out_end_of`). -/
theorem outX_end_of {α β : Type} {sig : KSig α β} {xi : α → KImg V → Prop} {m : α → EnvV → Bool → RM β}
    {n : Nat} {a : KArgs V α} {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (rmCX V sig xi m n).Outcome 0 a F ra t ⟨st, pc⟩ := by
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]; exact ConLecheX86.F2.Prove.F7.rmC.out_end_of V h h14 h15 hk hm

end OutX

end ConLecheX86.F2.Prove.F7.FamilyNeverZero
