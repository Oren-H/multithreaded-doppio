import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXArms
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXLeaf
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXEnd
import ConLecheX86.F2.Prove.Kept.ResWalkCode
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Kept.Fresh.X
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- **The two entries of `res_walk.s` meet their contracts**, for every bound `n` of the entry's `rsp`: one strong
induction on `n` for both labels (a callee is entered 16 bytes lower); the regions of `cuts` are run from `.entry`
(`res_walk`) and from `.set` (`res_walk_set`). -/
theorem resWalk_meets_both {k : Nat} (hk : XInfixAt rwCode k) :
    ∀ n, (resWalkXB n).Meets 0 (Kraken.Labels.label! "res_walk") ∧
      (resWalkSetXB n).Meets 0 (Kraken.Labels.label! "res_walk_set") := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n hboth =>
    have hih : ∀ m, m < n → (resWalkXB m).Meets 0 (Kraken.Labels.label! "res_walk") :=
      fun m hm => (hboth m hm).1
    have hihS : ∀ m, m < n → (resWalkSetXB m).Meets 0 (Kraken.Labels.label! "res_walk_set") :=
      fun m hm => (hboth m hm).2
    have hreg : ∀ (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut),
        (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) i := fun x R ra t i =>
      match i with
      | .entry => r_entry hk n x R ra t
      | .set => r_set hk n x R ra t
      | .two f a => r_two hk n hihS x R ra t f a
      | .k1 f a vis ws => r_k1 hk n hihS x R ra t f a vis ws
      | .lt ty w b => r_let hk n hih x R ra t ty w b
      | .fvar i ty => r_fvar hk n hih x R ra t i ty
      | .const c us => r_const hk n x R ra t c us
      | .proj sn i e => r_proj hk n hih x R ra t sn i e
      | .nat w => r_nat hk n x R ra t w
      | .str w => r_str hk n x R ra t w
      | .mark vis ws => r_mark hk n x R ra t vis ws
      | .no vis ws => r_no hk n x R ra t vis ws
    refine ⟨?_, ?_⟩
    · intro x R ra t hcall hargs hacc hstk
      have hmem := sysv_call_heap (by omega) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (cuts n x R ra t).runs_label (hreg x R ra t)
        .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem
    · intro x R ra t hcall hargs hacc hstk
      have hmem := sysv_call_heap (by omega) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (cuts n x R ra t).runs_label (hreg x R ra t)
        .set rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem resWalk_meets_code {k : Nat} (hk : XInfixAt rwCode k) :
    ∀ n, (resWalkXB n).Meets 0 (Kraken.Labels.label! "res_walk") :=
  fun n => (resWalk_meets_both hk n).1

end ConLecheX86.F2.Prove.Kept.Fresh.X
