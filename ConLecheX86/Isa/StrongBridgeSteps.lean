module

public import ConLecheX86.Check.TwoStepLemmas
public import ConLecheX86.Check.StatementTwoStep

open Kraken.X64

@[expose] public section

open X86WP.Heap
open Kraken (Labels)
open Kraken.X64.SysV Kraken.X64.Stack

namespace ConLecheX86.Check.StrongBridge

open ConLecheX86.Check

/-! ## 1. The checked step under a larger read set -/

/-- Every address of a span inside `S` is inside a larger set `S'`. -/
theorem spanIn_mono {S S' : Nat → Prop} (hm : ∀ x, S x → S' x) {r : Std.Rco Kraken.AddressBound}
    (h : V2.SpanIn S r) : V2.SpanIn S' r :=
  fun x h1 h2 => hm x (h x h1 h2)

/-- An effect tree whose requests pass the checks with the read set `Rd` passes them with a larger read set. -/
theorem allP_rd_mono {Rd Rd' Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState → Prop}
    (hm : ∀ x, Rd x → Rd' x) (e : Effects) (h : V2.AllP Rd Wr Ex post e) :
    V2.AllP Rd' Wr Ex post e := by
  induction e with
  | done _ => exact h
  | unimplemented _ => exact h.elim
  | gp_unaligned _ _ => exact h.elim
  | divide_error => exact h.elim
  | unaligned_sp _ => exact h.elim
  | nonmem_load _ _ _ _ _ => exact h.elim
  | nonmem_store _ _ _ _ _ => exact h.elim
  | nonmem_rmw => exact h.elim
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ ih => exact ⟨spanIn_mono hm h.1, ih () h.2⟩
  | require_write_access _ _ ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access _ _ ih => exact ⟨h.1, ih () h.2⟩

/-- A checked step with the read set `Rd` is a checked step with a larger read set. -/
theorem step1P_rd_mono {Rd Rd' Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {e : Executable}
    {s : MachineState} {post : MachineState → Prop} (hm : ∀ x, Rd x → Rd' x)
    (h : V2.step1P Rd Wr Ex e s post) : V2.step1P Rd' Wr Ex e s post :=
  allP_rd_mono hm _ h

/-! ## 2. The two run forms under a weaker step relation -/

/-- `Eventually` under a step relation that holds wherever the first one holds. -/
theorem eventually_trans_mono {f g : MachineState → (MachineState → Prop) → Prop}
    {post : MachineState → Prop} {s : MachineState} (hm : ∀ s p, f s p → g s p)
    (h : Eventually f post s) : Eventually g post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid ht _ ih => exact .step s mid (hm s mid ht) ih

/-- `FirstReach` under a step relation that holds wherever the first one holds. -/
theorem firstReach_trans_mono {f g : MachineState → (MachineState → Prop) → Prop}
    {stop post : MachineState → Prop} {s : MachineState} (hm : ∀ s p, f s p → g s p)
    (h : FirstReach f stop post s) : FirstReach g stop post s := by
  induction h with
  | done s hs hp => exact .done s hs hp
  | step s mid hns ht _ ih => exact .step s mid hns (hm s mid ht) ih

end ConLecheX86.Check.StrongBridge
