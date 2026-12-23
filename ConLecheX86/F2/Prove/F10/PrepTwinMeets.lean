import ConLecheX86.F2.Prove.F10.PrepTwinFKC16
import ConLecheX86.F2.Prove.F10.PrepCutsC16T
import ConLecheX86.F2.Prove.F10.PrepRAC16T
import ConLecheX86.F2.Prove.F10.PrepRMC16T
import ConLecheX86.F2.Prove.F10.PrepRCC16T
import ConLecheX86.F2.Prove.F10.PrepRBC16T
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

/-- **`pr_prepare` meets the twin contract** at every placement `k` of the code, given the hoist's twin over the
same view with any reservation `dh`. -/
theorem prPrepareT_meets_code {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k)
    {dh : Nat} (hdh : dh + 48 < 2 ^ 64)
    (hh : (F2.Prove.F10.PrepTwinC16.hoistCK H K).Meets dh (Kraken.Labels.label! "pr_hoist")) :
    (F2.Prove.F10.PrepTwinC16.prPrepCK H K).Meets (dh + 48)
      (Kraken.Labels.label! "pr_prepare") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dh x R ra t).runs_label (fun
      | .entry => r_entryT K hk dh hdh x R ra t
      | .aRec cs => r_aRecT K hk dh x R ra t cs
      | .aMem cs blk nm => r_aMemT K hk dh x R ra t cs blk nm
      | .cK cs => r_cKT K hk dh x R ra t cs
      | .cJ cs => r_cJT K hk dh x R ra t cs
      | .bRec cs => r_bRecT K hk dh x R ra t cs
      | .fK cs => r_fKT K hk dh hh x R ra t cs)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F10.PrepareC16
