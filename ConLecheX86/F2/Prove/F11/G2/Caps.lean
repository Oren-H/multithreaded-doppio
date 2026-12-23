import ConLecheX86.F2.Prove.F11.G2.CapsR0
import ConLecheX86.F2.Prove.F11.G2.CapsR1
import ConLecheX86.F2.Prove.F11.G2.CapsR2
import ConLecheX86.F2.Prove.F11.G2.CapsR3
import ConLecheX86.F2.Prove.F11.G2.CapsR4
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.CapsR0
import ConLecheX86.Prove.F11.G2.CapsR1
import ConLecheX86.Prove.F11.G2.CapsR2
import ConLecheX86.Prove.F11.G2.CapsR3
import ConLecheX86.Prove.F11.G2.CapsR4

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Caps

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

section Proof

variable [XHost] (T : TierI)

theorem caps_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G2.Caps.code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfz : (formerShapeG T nd).Meets 0 (Kraken.Labels.label! "ib_former_shape"))
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfl : (flagsAtG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (capsC T FA nd).Meets 0 (Kraken.Labels.label! "ib_caps_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T FA nd x R ra t).runs_label
    (fun
      | .entry => r_entry_pf T hk FA nd hfz x R ra t
      | .all g => r_all_pf T hk FA nd hal x R ra t g
      | .allp g => r_allp_pf T hk FA nd x R ra t g
      | .alld g => r_alld_pf T hk FA nd x R ra t g
      | .csz g => r_csz_pf T hk FA nd hal x R ra t g
      | .ctp g => r_ctp_pf T hk FA nd x R ra t g
      | .ctd g => r_ctd_pf T hk FA nd hfl x R ra t g
      | .done g => r_done_pf T hk FA nd x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

/-- **`ib_caps_at` meets its contract.** -/
theorem ib_caps_at_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_caps_at k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfz : (formerShapeG T nd).Meets 0 (Kraken.Labels.label! "ib_former_shape"))
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfl : (flagsAtG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (capsC T FA nd).Meets 0 (Kraken.Labels.label! "ib_caps_at") :=
  caps_meets_code T (code_eq_text ▸ hk) FA nd hfz hal hfl

end Proof

end ConLecheX86.F2.Prove.F11.G2.Caps
