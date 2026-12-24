import X86WP.Mech.CallRoom
import X86WP.Loop.Cuts
import X86WP.Heap.Extra

open Kraken.X64

@[expose] public section

open Kraken (Labels WellFormedLayout)
open Kraken.X64.Stack Kraken.X64.SysV
open X86WP X86WP.Heap X86WP.Mech

namespace ConLecheX86.F2.Prove.Kept.Fresh.E

/-- **The call of a routine with a run statement**: the 8 bytes below the stack pointer are owned; from the callee's entry every run stops where `T ra` holds; where that is the return address,
the block goes on, and elsewhere it is an exit of the block. -/
theorem wpS_call_runs [XHost] {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (htgt : ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    (hown : ∀ m, M m → ∃ F, m =⋆ Owned 8 (s.regs.get64 .rsp - 8) ⋆ F) (hw : WrOK (s.regs.get64 .rsp - 8) 8) {T : Int64 → MachineState → Prop}
    (hrun : ∀ m, M m → ∀ ra, Runs (Int64.ofBitVec a) (callEntry { s with dmem := m } ra) (T ra))
    (hT : ∀ ra st, T ra st → (st.pc = ra ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s M := by
  intro m hm
  apply Program.wpC_cons
  intro k hk
  obtain ⟨F, hF⟩ := hown m hm
  have h := call_step (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl (s := { s with dmem := m }) (htgt m hm _) hF hw
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (eventually_trans _ _ _ _ (hrun m hm (Host.addrOf (k + 0 + 1))) fun st hst => Eventually.done _ (hT (Host.addrOf (k + 0 + 1)) st hst))
  simpa using h

end ConLecheX86.F2.Prove.Kept.Fresh.E
