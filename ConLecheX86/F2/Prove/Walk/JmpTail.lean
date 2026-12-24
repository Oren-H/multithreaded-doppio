import ConLecheX86.Prove.Kept.Tail
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Walk.WholeCall

open Kraken.X64

open Kraken.X64.SysV (SavedRegs)
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- **The tail jump at the reservation `d`**: from the jump state `s`, every run of the callee `c` at its entry
`e` reaches an outcome of the walk's contract `C` entered at `t` with the frame `R`. -/
theorem jmp_tail {α β : Type} {c : Contract β} {C : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e)
    {y : β} {x : α} {F R : SepProp} {ra : Int64} {t s : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : SavedRegs t s) (hkept : Kept t s) (hdf : s.df = false)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hd : d ≤ 2 ^ 64)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre y s.noMem ∗ (F ∗ R)))
    (hargs : c.args y s.noMem) (hacc : c.acc y s.noMem) (hstk : StackOK d s)
    (hpost : ∀ u, (c.post y s.noMem u ∗ F) ⊢ C.post x t.noMem u)
    (hres : ∀ u, c.res y s.noMem u → C.res x t.noMem u)
    (hends : ∀ a u, c.ends y s.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome d x R ra t st → Q st) :
    Runs e s Q :=
  Contract.Meets.use hc (ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf hd hm) hargs hacc hstk
    (fun _ hst => Eventually.done _
      (hQ _ (ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp hsaved hkept hpost hres hends)))

theorem jmp_tailW {α β : Type} {c : Contract β} {X : β → SepProp → Int64 → MachineData → MachineState → Prop} {C : Contract α} {d : Nat} {e : Int64} (hc : Whole.MeetsW c X d e)
    {y : β} {x : α} {F R : SepProp} {ra : Int64} {t s : MachineData} (hsp : s.regs.rsp = t.regs.rsp) (hsaved : SavedRegs t s) (hkept : Kept t s) (hdf : s.df = false)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hd : d ≤ 2 ^ 64)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre y s.noMem ∗ (F ∗ R)))
    (hargs : c.args y s.noMem) (hacc : c.acc y s.noMem) (hstk : StackOK d s) (hpost : ∀ u, (c.post y s.noMem u ∗ F) ⊢ C.post x t.noMem u)
    (hres : ∀ u, c.res y s.noMem u → C.res x t.noMem u) (hends : ∀ a u, c.ends y s.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome d x R ra t st → Q st) (hX : ∀ st, X y (F ∗ R) ra s st → Runs st.pc st.data Q) : Runs e s Q :=
  runs_trans (hc y (F ∗ R) ra s (ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf hd hm) hargs hacc hstk) fun st hst => hst.elim
    (fun h => Eventually.done _ (hQ _ (ConLecheX86.Prove.Kept.Tail.outcome_tail h hsp hsaved hkept hpost hres hends))) (hX st)

end ConLecheX86.F2.Prove.Walk
