import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.IotaBModel
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86Text.G7b1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7.IotaB.ISpine

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The bulk path: the whole buffer as the callee's range -/

/-! ## The chain path: the loop's facts -/

theorem exitS_tail {α : Type} [XHost] {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α}
    {R : SepProp} {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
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

variable (V : KView) [XHost]

/-! ## The cut table -/

/-! ## The entry region: the test `n = t + 1`, the tail jump, the prologue -/

/-! ## The chain region: the loop `inst_spine__chain` -/

/-! ## The contract -/

end ConLecheX86.Prove.F7.IotaB.ISpine
