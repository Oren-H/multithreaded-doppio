import ConLecheX86.Prove.F1.PaIndResTy
import ConLecheX86.Prove.F1.PaIndResCt
import ConLecheX86.Prove.F1.PaIndResCtn
import ConLecheX86.Prove.F1.PaIndResRc
import ConLecheX86.Prove.F1.PaIndResRu

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]

/-- **`pa_ind_res`, the code blocks.** Placed anywhere, with `pa_rlist` meeting its contract. -/
theorem pa_ind_res_meets_code {k : Nat} (hk : XInfixAt code k)
    (hrl : PaRlist.rlC.Meets 0 (Kraken.Labels.label! "pa_rlist")) :
    iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hW := rlW_meets hrl
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .ty j => r_ty hk hW x R ra t j
      | .ct j => r_ct hk x R ra t j
      | .ctb j => r_ctb hk x R ra t j
      | .ctn j => r_ctn hk x R ra t j
      | .rc j => r_rc hk hW x R ra t j
      | .ru j u => r_ru hk x R ra t j u)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PaIndRes
