import ConLecheX86.F2.Prove.F11.G2.SumCtorR1
import ConLecheX86.F2.Prove.F11.G2.SumCtorR2
import ConLecheX86.F2.Prove.F11.G2.SumCtorR3
import ConLecheX86.F2.Prove.F11.G2.SumCtorR4
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G2.SumCtorCutsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

section Result

variable [XHost] (T : TierI)

/-- **`ib_check_sum_ctor` meets its contract** on every host that holds the file's code, at every placement `k`. -/
theorem sum_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcv : (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hres : (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid"))
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hpl : (paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry_pf T hk nd hcv hsp hres hop hsd hpl hmc hsl hal hsf x R ra t
      | .pins g => r_pins_pf T hk nd x R ra t g
      | .doms g => r_doms_pf T hk nd hcr x R ra t g
      | .idx g => r_idx_pf T hk nd hcr hfs x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

theorem ib_check_sum_ctor_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_sum_ctor k)
    (nd : Nat)
    (hcv : (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hres : (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid"))
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hpl : (paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor") :=
  sum_meets_code T (code_eq_text ▸ hk) nd hcv hsp hres hop hsd hpl hmc hsl hal hsf hcr hfs

end Result

end ConLecheX86.F2.Prove.F11.G2.SumCtor
