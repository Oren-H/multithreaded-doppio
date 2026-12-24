import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIEntry
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkITypes
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkITele
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkICtors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable [XHost] (T : TierI)

/-- `ib_params_ok` meets `paramsOkIC32 T nd` on every host that holds the file's code, at every placement `k`. -/
theorem params_ok_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.ParamsOk.code k) (nd : Nat) :
    (paramsOkIC32 T nd).Meets 0 (Kraken.Labels.label! "ib_params_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T nd hk x R ra t
      | .types i => r_types T nd hk x R ra t i
      | .tele i n cur F ty => r_tele T nd hk x R ra t i n cur F ty
      | .ctors j => r_ctors T nd hk x R ra t j)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
