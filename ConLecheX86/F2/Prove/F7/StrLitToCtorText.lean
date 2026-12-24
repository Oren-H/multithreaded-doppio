import ConLecheX86.F2.Prove.F7.StrLitToCtor
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Slc

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Slc
set_option maxRecDepth 8192

theorem code_eq_text : ConLecheX86.Text.F2.fn.str_lit_to_ctor = code := by rfl

variable [XHost]

theorem strLit_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.str_lit_to_ctor k)
    (hnat : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    strLitC.Meets 32 (Kraken.Labels.label! "str_lit_to_ctor") := by
  rw [code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
    | .entry => r_entry hk x R ra t hal hstk hdf hargs hacc
    | .loop pre suf e st img g => r_loop hk x R ra t hargs hacc hstk hnat happ pre suf e st img g
    | .mk pre suf c e st img g => r_mk hk x R ra t hargs hacc hstk hnat happ pre suf c e st img g)
    .entry rfl rfl hmem

end ConLecheX86.F2.Prove.F7.Slc
