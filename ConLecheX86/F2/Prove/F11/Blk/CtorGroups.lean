import ConLecheX86.F2.Prove.F11.Blk.CGRP1
import ConLecheX86.F2.Prove.F11.Blk.CGRHead
import ConLecheX86.F2.Prove.F11.Blk.CGRFind
import ConLecheX86.F2.Prove.F11.Blk.CGRSt
import ConLecheX86.F2.Prove.F11.Blk.CGRM
import ConLecheX86.F2.Prove.F11.Blk.CGREntry
import ConLecheX86.F2.Prove.F11.Blk.CGRJ
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGRP1
import ConLecheX86.Prove.F11.Blk.CGFacts
import ConLecheX86.Prove.F11.Blk.CGRSt
import ConLecheX86.Prove.F11.Blk.CGRM
import ConLecheX86.Prove.F11.Blk.CGREntry
import ConLecheX86.Prove.F11.Blk.CGRJ

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

theorem cg_meets_code_of {k : Nat} (hk : XInfixAt code k)
    (hsp : (ConLecheX86.F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hE : ∀ (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .entry)
    (hJ : ∀ (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .j) :
    (ctorGroupsC σ).Meets 0 (Kraken.Labels.label! "ib_ctor_groups") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => hE x R ra t
      | .p1 => r_p1 hk hsp x R ra t
      | .head => r_head hk x R ra t
      | .find => r_find hk x R ra t
      | .st => r_st hk x R ra t
      | .m => r_m hk x R ra t
      | .j => hJ x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem ib_ctor_groups_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ctor_groups k)
    (hsp : (ConLecheX86.F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hE : ∀ (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .entry)
    (hJ : ∀ (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts x R ra t).Region ((ctorGroupsC σ).Outcome 0 x R ra t) .j) :
    (ctorGroupsC σ).Meets 0 (Kraken.Labels.label! "ib_ctor_groups") :=
  cg_meets_code_of (code_eq_text ▸ hk) hsp hE hJ

/-- **`ib_ctor_groups` meets `ctorGroupsC σ`**, relative to `ib_alloc`'s `ibAllocC` and `ib_strip_pis_body`'s
`stripPisBodyC σ`, at every placement `k` of the reader's reading of the pinned text. -/
theorem ib_ctor_groups_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ctor_groups k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsp : (ConLecheX86.F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body")) :
    (ctorGroupsC σ).Meets 0 (Kraken.Labels.label! "ib_ctor_groups") :=
  ib_ctor_groups_meets_of_regions hk hsp (r_entry (code_eq_text ▸ hk) hal) (r_j (code_eq_text ▸ hk))

end ConLecheX86.F2.Prove.F11.Blk
