import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable [XHost]

/-- A contract for handles below `m` holds for handles below `m' ≤ m`. -/
theorem crGoBelowX_mono {ans : Handle → Option Bool} {m m' : Nat} {e : Int64}
    (h : MeetsW (crGoBelowX ans m) (FullC ans) 0 e) (hm : m' ≤ m) : MeetsW (crGoBelowX ans m') (FullC ans) 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, Nat.lt_of_lt_of_le hargs.2 hm⟩ hacc hstk

/-- The contract for all handles from the contract below every bound. -/
theorem crGoX_of_below {ans : Handle → Option Bool} {e : Int64} (h : ∀ n, MeetsW (crGoBelowX ans n) (FullC ans) 0 e) :
    MeetsW (crGoX ans) (FullC ans) 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h (x.h + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- `cr_go_set`'s contract for handles below `m` holds for handles below `m' ≤ m`. -/
theorem crGoSetBelowX_mono {ans : Handle → Option Bool} {m m' : Nat} {e : Int64}
    (h : MeetsW (crGoSetBelowX ans m) (FullC ans) 0 e) (hm : m' ≤ m) : MeetsW (crGoSetBelowX ans m') (FullC ans) 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, Nat.lt_of_lt_of_le hargs.2 hm⟩ hacc hstk

/-- **`cr_go` and `cr_go_set` from their regions** (the induction on the bound `n`): a call of either on a handle
below `n + 1` makes its calls of `cr_go` and `cr_go_set` on handles below its own, hence below `n`; `cr_go` runs
from the cut `.entry`, `cr_go_set` from the cut `.set` of the same table. -/
theorem crGoSet_below_of_regions (ans : Handle → Option Bool)
    (hreg : ∀ (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go") →
      MeetsW (crGoSetBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") →
      ∀ i, (cuts ans x R ra t).Region (OutC ans x R ra t) i) :
    ∀ n, MeetsW (crGoBelowX ans n) (FullC ans) 0 (Kraken.Labels.label! "cr_go") ∧
      MeetsW (crGoSetBelowX ans n) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro x R ra t _ hargs
      exact absurd hargs.2 (Nat.not_lt_zero _)
    · intro x R ra t _ hargs
      exact absurd hargs.2 (Nat.not_lt_zero _)
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro x R ra t hcall hargs hacc hstk
      have hb : MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go") :=
        crGoBelowX_mono ih.1 (Nat.le_of_lt_succ hargs.2)
      have hbs : MeetsW (crGoSetBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") :=
        crGoSetBelowX_mono ih.2 (Nat.le_of_lt_succ hargs.2)
      have hmem := sysv_call_heap (by lia) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (cuts ans x R ra t).runs_label (hreg x R ra t hb hbs) .entry rfl
        ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by decide)⟩ hmem
    · intro x R ra t hcall hargs hacc hstk
      have hb : MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go") :=
        crGoBelowX_mono ih.1 (Nat.le_of_lt_succ hargs.2)
      have hbs : MeetsW (crGoSetBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") :=
        crGoSetBelowX_mono ih.2 (Nat.le_of_lt_succ hargs.2)
      have hmem := sysv_call_heap (by lia) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (cuts ans x R ra t).runs_label (hreg x R ra t hb hbs) .set rfl
        ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1.1, hargs.1.2, hacc, hal, hstk.ret (by decide)⟩ hmem

/-- **`cr_go` from its regions.** -/
theorem crGo_below_of_regions (ans : Handle → Option Bool)
    (hreg : ∀ (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go") →
      MeetsW (crGoSetBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") →
      ∀ i, (cuts ans x R ra t).Region (OutC ans x R ra t) i) :
    ∀ n, MeetsW (crGoBelowX ans n) (FullC ans) 0 (Kraken.Labels.label! "cr_go") :=
  fun n => (crGoSet_below_of_regions ans hreg n).1

/-- **`cr_go` meets `crGoX ans`** from its regions. -/
theorem crGo_meets_of_regions (ans : Handle → Option Bool)
    (hreg : ∀ (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go") →
      MeetsW (crGoSetBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") →
      ∀ i, (cuts ans x R ra t).Region (OutC ans x R ra t) i) :
    MeetsW (crGoX ans) (FullC ans) 0 (Kraken.Labels.label! "cr_go") :=
  crGoX_of_below (crGo_below_of_regions ans hreg)

end ConLecheX86.F2.Prove.F9.Cr
