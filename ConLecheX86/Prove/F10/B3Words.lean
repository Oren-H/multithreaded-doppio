import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost)

namespace ConLecheX86.Prove.F10.B3

variable [XHost]

/-- **A tail jump as an exit of a region**: the exit at a contract's entry, with the state in the contract's call
form (return cell on top, `d` bytes reserved), runs to every outcome the caller's continuation accepts. -/
theorem exitS_tail {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp}
    {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

namespace Eql

end Eql

end ConLecheX86.Prove.F10.B3
