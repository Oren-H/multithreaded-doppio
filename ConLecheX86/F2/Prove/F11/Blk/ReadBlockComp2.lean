import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F11 (TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

variable [XHost] (T : TierI) (nd : Nat)

/-- A cut from which every run reaches the contract's outcome has its region. -/
theorem r_of_runs {a : IArgs T RbA} {R : SepProp} {ra : Int64} {t : MachineData} {i : Cut T}
    (h : ∀ s, (cuts T nd a R ra t).pre i s → ∀ m, (cuts T nd a R ra t).mem i s m →
      Runs ((cuts T nd a R ra t).addr i) { s with dmem := m } ((readBlockIC T nd).Outcome 0 a R ra t)) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) i :=
  fun s hp m hm => (h s hp m hm).mono fun _ h => Or.inl h

/-- A cut whose entry condition is `False` has its region. -/
theorem r_vac {a : IArgs T RbA} {R : SepProp} {ra : Int64} {t : MachineData} {i : Cut T}
    (h : ∀ s, ¬ (cuts T nd a R ra t).pre i s) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) i :=
  fun s hp => absurd hp (h s)

/-- **The fixpoint**: every cut's region gives the contract at the label `ib_read_block`. -/
theorem rb_meets_regions
    (hr : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) i) :
    (readBlockIC T nd).Meets 0 (Kraken.Labels.label! "ib_read_block") := by
  intro x R ra t hcall hargs hacc _hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (hr x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Blk.RbCut
