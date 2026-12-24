import ConLecheX86.Hand.Prove.F1.PsStrFastUtf8
import ConLecheX86.Hand.Prove.F1.PsStrFastEsc

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.F1.PsStrFast

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes clsAddr psStrC)

variable [XHost]

/-- **`ps_str` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem psStr_meets_code {k : Nat} (hk : XInfixAt code k) :
    psStrC.Meets 0 (Kraken.Labels.label! "ps_str") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .fast i => r_fast hk x R ra t i | .utf8F i => r_utf8F hk x R ra t i
         | .ctest i j => r_ctest hk x R ra t i j | .esc i A => r_esc hk x R ra t i A
         | .estore i A w => r_estore hk x R ra t i A w | .u i A => r_u hk x R ra t i A
         | .ubmp i A u => r_ubmp hk x R ra t i A u | .copy i A => r_copy hk x R ra t i A
         | .utf8C i A => r_utf8C hk x R ra t i A | .ucl j n i A => r_ucl hk x R ra t j n i A
         | .bad i Fr => r_bad hk x R ra t i Fr)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Hand.Prove.F1.PsStrFast
