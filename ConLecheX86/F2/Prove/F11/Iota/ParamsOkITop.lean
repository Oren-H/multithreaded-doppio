import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIEntry
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkITypes
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkITele
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkICtors
import ConLecheX86Text.F2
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

theorem code_eq_text : ConLecheX86.F2.Prove.F11.Iota.ParamsOk.code = ConLecheX86.Text.F2.fn.ib_params_ok := by rfl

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

/-- **`ib_params_ok` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_params_ok`, placed anywhere in any host program, meets `paramsOkIC32 T nd`: for
every model state the bytes stand for (`KRep`) and every block at word `o < 2^32` of BLOCK (lent read-only, with
the `S_BLOCK_BASE` word) that decodes to `block` with live handles, the call returns with M4b's
`indParamsOk nPd block` run from that state (its answer in `eax`), the state, the image and the room unchanged. -/
theorem ib_params_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_params_ok k) (nd : Nat) :
    (paramsOkIC32 T nd).Meets 0 (Kraken.Labels.label! "ib_params_ok") :=
  params_ok_meets_code T (code_eq_text ▸ hk) nd

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
