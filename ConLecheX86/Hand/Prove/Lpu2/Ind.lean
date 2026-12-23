import ConLecheX86.Hand.Prove.Lpu2.Cuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu2

variable [XHost]

/-- The contract holds with a stronger extra precondition. -/
theorem lpu2Q_mono {Rq Rq' : U2Args → MachineData → Prop} {e : Int64} (h : (lpu2Q Rq).Meets 0 e)
    (hm : ∀ x t, Rq' x t → Rq x t) : (lpu2Q Rq').Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, hm _ _ hargs.2⟩ hacc hstk

/-- The regions of `u2cuts` for every ghost whose calls meet the contract below its handle. -/
def U2Regions : Prop :=
  ∀ (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData),
    (lpu2Q fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu2_go") →
    ∀ i, (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) i

/-- **`lpu2_go` below every bound**, from the regions (the induction on the bound). -/
theorem lpu2_below (hreg : U2Regions) :
    ∀ n, (lpu2Q fun y _ => y.h < n).Meets 0 (Kraken.Labels.label! "lpu2_go") := by
  intro n
  induction n with
  | zero =>
    intro x R ra t _ hargs
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hr : ∀ i, (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) i :=
      hreg x R ra t (lpu2Q_mono ih fun _ _ h => Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hargs.2))
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (u2cuts x R ra t).runs_label hr .entry rfl
      ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by decide)⟩ hmem

/-- `lpu2_go`'s contract for every handle, from the regions. -/
theorem lpu2_go_of (hreg : U2Regions) : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact lpu2_below hreg (x.h + 1) x R ra t hcall ⟨hargs.1, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.Hand.Prove.Lpu2
