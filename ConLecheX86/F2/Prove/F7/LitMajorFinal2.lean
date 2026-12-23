import ConLecheX86.F2.Prove.F7.LitMajorMeets2
import ConLecheX86.F2.Prove.F7.LitMajorLimb2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.M3c (mkNatLitHF2 mkAppHF2)
open ConLeche (natZeroName natSuccName)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`lit_major_to_ctor`'s code meets its contract** at every placement `k`, when the code at its callees meets
theirs: `lit_ok`, `st_mk_natlit`, `st_mk_app` and
`st_mk_bignat` in the knot form at `fuelTop` (stack use `nl`, `nn`, `na`, `nb` below `rsp`), and the view's `H`
slots 70 and 71 hold the handles of `Nat.zero` and `Nat.succ` (`NatSlotRuns V`). -/
theorem lit_major_to_ctor_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat) {nl nn na nb : Nat}
    (hnl : nl + 32 ≤ cStackSlack) (hnn : nn + 32 ≤ cStackSlack) (hna : na + 32 ≤ cStackSlack)
    (hnb : nb + 32 ≤ cStackSlack)
    (hlit : (litOkK V nl).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hnat : (mkNatLitK V nn).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbn : (ConLecheX86.F2.Prove.F7.mkBigNatK V nb).Meets 0 (Kraken.Labels.label! "st_mk_bignat"))
    (hS : NatSlotRuns V) :
    (ConLecheX86.F2.Prove.F7.litMajorC V K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [ConLecheX86.F2.Prove.F7.litMajorC, ConLecheX86.F2.Prove.F7.rmC, KnotWords, LimitCell, FuelCell,
    TowerCell, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk n hnl hnn hlit hnat hS x R ra t
      | .limb g => r_limb V K hk n hnn hnb hnat hbn hS x R ra t g
      | .succ g => r_succ V K hk n hna happ hS x R ra t g) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
