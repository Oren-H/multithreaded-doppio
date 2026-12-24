import ConLecheX86.Hand.Prove.Lpu.Cuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu

variable [XHost]

/-- A contract of the mask walk holds with a stronger extra precondition. -/
theorem lpuQ_mono {Rq Rq' : UArgs → MachineData → Prop} {e : Int64} (h : (lpuQ Rq).Meets 0 e)
    (hm : ∀ x t, Rq' x t → Rq x t) : (lpuQ Rq').Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, hm _ _ hargs.2⟩ hacc hstk

/-- The regions of `ucuts` for every ghost whose calls meet the contracts below its handle. -/
def URegions : Prop :=
  ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go") →
    (lpuMQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go_m") →
    ∀ i, (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) i

/-- **The three entries below every bound**, from the regions (the induction on the bound). -/
theorem lpu_below (hreg : URegions) :
    ∀ n, (lpuQ fun y _ => y.h < n).Meets 0 (Kraken.Labels.label! "lpu_go") ∧
      (lpuSetQ fun y _ => y.h < n).Meets 0 (Kraken.Labels.label! "lpu_go_set") ∧
      (lpuMQ fun y _ => y.h < n).Meets 0 (Kraken.Labels.label! "lpu_go_m") := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x R ra t _ hargs
      exact absurd hargs.2 (Nat.not_lt_zero _)
    · intro x R ra t _ hargs
      exact absurd hargs.2.2 (Nat.not_lt_zero _)
    · intro x R ra t _ hargs
      exact absurd hargs.2.2.2 (Nat.not_lt_zero _)
  | succ n ih =>
    have hr : ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData), x.h < n + 1 →
        ∀ i, (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) i := fun x R ra t hx =>
      hreg x R ra t (lpuQ_mono ih.1 fun _ _ h => Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hx))
        (lpuQ_mono ih.2.2 fun _ _ h => ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2 (Nat.le_of_lt_succ hx)⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro x R ra t hcall hargs hacc hstk
      have hmem := sysv_call_heap (by omega) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (ucuts x R ra t).runs_label (hr x R ra t hargs.2) .entry rfl
        ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by decide)⟩ hmem
    · intro x R ra t hcall hargs hacc hstk
      have hmem := sysv_call_heap (by omega) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (ucuts x R ra t).runs_label (hr x R ra t hargs.2.2) .eset rfl
        ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by decide), hargs.2.1⟩ hmem
    · intro x R ra t hcall hargs hacc hstk
      have hmem := sysv_call_heap (by omega) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (ucuts x R ra t).runs_label (hr x R ra t hargs.2.2.2) .em rfl
        ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by decide), hargs.2.1, hargs.2.2.1⟩ hmem

/-- `lpu_go`'s contract for every handle, from the regions. -/
theorem lpu_go_of (hreg : URegions) : lpuC.Meets 0 (Kraken.Labels.label! "lpu_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact (lpu_below hreg (x.h + 1)).1 x R ra t hcall ⟨hargs.1, Nat.lt_succ_self _⟩ hacc hstk

/-- `lpu_go_set`'s contract for every handle, from the regions. -/
theorem lpu_go_set_of (hreg : URegions) : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set") := by
  intro x R ra t hcall hargs hacc hstk
  exact (lpu_below hreg (x.h + 1)).2.1 x R ra t hcall ⟨hargs.1, hargs.2.1, Nat.lt_succ_self _⟩ hacc hstk

/-- `lpu_go_m`'s contract for every handle, from the regions. -/
theorem lpu_go_m_of (hreg : URegions) : lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m") := by
  intro x R ra t hcall hargs hacc hstk
  exact (lpu_below hreg (x.h + 1)).2.2 x R ra t hcall
    ⟨hargs.1, hargs.2.1, hargs.2.2.1, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.Hand.Prove.Lpu
