import ConLecheX86.F2.Prove.F7.Knot
import X86WP.Heap.Extra
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.KOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] (V : KView)

/-- **A give-up** of a function in the knot form: a give-up target, `r14`, `r15`, DF and `Kept` as at the call
`t`, any bytes and the caller's frame `F` in memory. -/
theorem rmC.out_end {α β : Type} {sig : ConLecheX86.Prove.F7.KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {a : KArgs V α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (rmC V sig m n).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- **A callee's give-up is the function's** (`GiveUpAt.trans`): the callee was entered at `t'` with the caller's
`r14`, `r15` and `Kept t t'`. -/
theorem rmC.out_end_of {α β : Type} {sig : ConLecheX86.Prove.F7.KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {a : KArgs V α}
    {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (rmC V sig m n).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- **The return** of a function in the knot form, reservation 0: `rsp` one cell above the entry's, DF clear, the
callee-saved registers and `Kept` as at the call, the model's run with its answer in the return registers, the new
image standing for the new state, and in memory the return cell (as a region), the post's cells at the new image
and the caller's frame `F`. -/
theorem rmC.out_ret {α β : Type} {sig : ConLecheX86.Prove.F7.KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {a : KArgs V α}
    {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : β) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells V a.S a.B x' ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (rmC V sig m n).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

end ConLecheX86.F2.Prove.F7
