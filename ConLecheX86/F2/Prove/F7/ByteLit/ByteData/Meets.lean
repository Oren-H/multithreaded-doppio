import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Entry
import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Done
import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Body

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ByteData
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- **`byte_lit_data` meets its contract** (`byteDataK`) at every placement of its code, when the two makers it calls meet
theirs: the call returns the handle that con-leche's `byteLitData` of the bytes has in the store, or ends at an exit. -/
theorem byte_lit_data_meets_code [XHost] (V : KView) {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 32 ≤ nd)
    (hnat : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : (mkAppK V nc).Meets 0 (Kraken.Labels.label! "st_mk_app")) (hview : LitView V) :
    (byteDataK V nd).Meets 0 (Kraken.Labels.label! "byte_lit_data") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [byteDataK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hargs.2.2.1.2
  exact (cuts V nd x b R ra t).runs_label
    (fun
      | .entry => r_entry V hk hnd hview x b hb R ra t
      | .loop j e σ' x' φ' => (Nat.eq_zero_or_pos j).elim
          (fun h0 => r_done V hk hnd hnat happ hview x b hb R ra t hargs hacc j e σ' x' φ' h0)
          (fun h0 => r_body V hk hnd hnat happ hview x b hb R ra t hargs hacc j e σ' x' φ' h0)) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.ByteData
