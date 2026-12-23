import ConLecheX86.Hand.Prove.F1.PsHexLoop
import ConLecheX86.Hand.Prove.F1.PsHexByte
import ConLecheX86.Hand.Prove.F1.PsHexEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes psStrC clsAddr)
open ConLecheX86.Prove.F1.PsStr (clsBytes)

namespace ConLecheX86.Hand.Prove.F1.PsHex

variable [XHost]

/-- **`ps_hex` meets its contract** on every host that holds its code, at every placement `k`, when the code at
`ps_str` meets `psStrC` with reservation `dg`. -/
theorem psHex_meets_code {k : Nat} (hk : XInfixAt code k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hstr : psStrC.Meets dg (Kraken.Labels.label! "ps_str")) :
    psHexC.Meets (dg + 16) (Kraken.Labels.label! "ps_hex") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg hstr x R ra t | .pair h => r_pair hk dg hdg x R ra t h
         | .lo h a => r_lo hk dg x R ra t h a | .byte h a b => r_byte hk dg x R ra t h a b)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Hand.Prove.F1.PsHex
