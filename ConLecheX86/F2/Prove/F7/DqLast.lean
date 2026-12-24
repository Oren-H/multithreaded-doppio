import ConLecheX86.F2.Prove.F7.DqLastEntry
import ConLecheX86.F2.Prove.F7.DqLastBody

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome

namespace ConLecheX86.F2.Prove.F7.DqLast
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem dq_last_meets_code {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (PW : PairPutI V P) (sv : SwView V)
    (hfa : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (hov : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (n : Nat)
    (hbody : ∀ f, n = f + 1 → 1 ≤ f → (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel")) :
    (lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [lastC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K P n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk hKd P sv n x R ra t
      | .way1 => r_way1 V K hk hKd P n x R ra t
      | .mark => r_mark V K hk hKd P hfa n x R ra t
      | .body => r_body V K hk hKd P PW hov n hbody x R ra t
      | .call => r_call V K hk P n hdq x R ra t
      | .got v σ1 x1 φ1 => r_got V K hk P n hsi x R ra t v σ1 x1 φ1) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hargs⟩ hmem

end ConLecheX86.F2.Prove.F7.DqLast
