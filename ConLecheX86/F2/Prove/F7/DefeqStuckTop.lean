import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`defeq_stuck` meets its contract, from its regions.** -/
theorem meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hreg : ∀ (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut V),
      (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) i) :
    (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armC, rmC, sigHHDB, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero,
    emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label (hreg x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hargs⟩ hmem

end ConLecheX86.F2.Prove.F7.DefeqStuck
