import ConLecheX86.F2.Prove.Walk.GoMBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

variable [XHost]

theorem goM_of_regions {V : Tables2} {dm dd : Nat}
    (hreg : ∀ (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (goMC V dm true dd).args x t.noMem → (goMC V dm true dd).acc x t.noMem → StackOK dd t → dd < 2 ^ 64 →
      t.regs.rsp.toBitVec.toNat % 16 = 8 → ∀ c, (cuts V dd x R ra t).Region (Post V dm dd x R ra t) c) :
    (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dd x R ra t).runs_label (hreg x R ra t hargs hacc hstk hdd hal) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.GoM
