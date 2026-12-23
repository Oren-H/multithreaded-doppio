import ConLecheX86.F2.Prove.Env.InstallQuotLem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env.InstallQuot

variable [XHost]

theorem meets_of_regions {V : Tables2}
    (h : ∀ (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut V),
      (cuts V x R ra t).Region ((installQuotC V).Outcome ConLecheX86.Prove.Env.InstallQuot.D x R ra t) i) :
    (installQuotC V).Meets ConLecheX86.Prove.Env.InstallQuot.D (Kraken.Labels.label! "env_install_quot") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hdi, hsi, hst⟩ := hargs
  exact (cuts V x R ra t).runs_label (h x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hal, hdi, hst, hacc, hstk⟩, hsi⟩
    hmem

end ConLecheX86.F2.Prove.Env.InstallQuot
