import ConLecheX86.F2.Prove.F11.G4T.FieldsOfHits
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfJudge
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfOcc
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfECHits
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfECJudge
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfECOcc
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOfHits
import ConLecheX86.Prove.F11.G4T.FieldsOfJudge
import ConLecheX86.Prove.F11.G4T.FieldsOf
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)

/-- **`ib_class_fields_of` meets `fieldsOfC T nd`** on every host that holds its code, at every placement `k`. -/
theorem ib_class_fields_of_meets_code_rok [XHost] (T : TierI) {k : Nat} (hk : XInfixAt code k) (nd ndN : Nat)
    (hnd : 96 + ndN ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hno : (nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders")) :
    (fieldsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_of") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd (by omega) hal x R ra t
      | .names j => r_names T hk nd (by omega) x R ra t j
      | .loop g => r_loop T hk nd (by omega) x R ra t g
      | .w g w => r_w T hk nd ndN hnd hno x R ra t g w
      | .hits g h j => r_hits T hk nd (by omega) x R ra t g h j
      | .judge g h => Judge.r_judge T hk nd (by omega) x R ra t g h
      | .occ g h => r_occ T hk nd (by omega) hpb x R ra t g h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

/-- **`ib_class_fields_of` meets the `ibEC` form of `fieldsOfC T nd`** (the environment of the image unchanged at the
return) on every host that holds its code, at every placement `k`. -/
theorem ib_class_fields_of_meets_code_rok_ec [XHost] (T : TierI) {k : Nat} (hk : XInfixAt code k) (nd ndN : Nat)
    (hnd : 96 + ndN ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hno : (nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders")) :
    (ibEC T (sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_class_fields_of") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => EC.r_entryE T hk nd (by omega) hal x R ra t
      | .names j => EC.r_namesE T hk nd (by omega) x R ra t j
      | .loop g => EC.r_loopE T hk nd (by omega) x R ra t g
      | .w g w => EC.r_wE T hk nd ndN hnd hno x R ra t g w
      | .hits g h j => EC.r_hitsE T hk nd (by omega) x R ra t g h j
      | .judge g h => EC.r_judgeE T hk nd (by omega) x R ra t g h
      | .occ g h => EC.r_occE T hk nd (by omega) hpb x R ra t g h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs.1, hacc⟩ hmem

theorem ib_class_fields_of_meets_rok_ec [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_of k) (nd ndN : Nat) (hnd : 96 + ndN ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hno : (nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders")) :
    (ibEC T (sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_class_fields_of") :=
  ib_class_fields_of_meets_code_rok_ec T (code_eq_text ▸ hk) nd ndN hnd hal hno hpb

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf
