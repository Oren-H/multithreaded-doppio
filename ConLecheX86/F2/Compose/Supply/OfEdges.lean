import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.Prove.F11.View
import ConLecheX86.Compose.HostOf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.OfEdges

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.Ind
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

abbrev RokEC [XHost] : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_of k → ∀ (nd ndN : Nat), 96 + ndN ≤ nd →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
    (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders") →
    (ConLecheX86.F2.Prove.F11.ibEC T (ConLecheX86.Prove.F11.G4T.FieldsOf.sig nd)
        (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.model T) (fun _ => True)
        (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_class_fields_of")

/-- **`ib_class_fields_of` at the form its callers ask for**, from `H_rok_ec`, with the callee's placement as a plain infix
premise through `HostOf.placed`. -/
theorem fieldsOfEC_of_infix {code ro : Program} [XHost] [ConLecheX86.Compose.HostOf code ro]
    (H_rok_ec : RokEC) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hinf : ConLecheX86.Text.F2.fn.ib_class_fields_of <:+: code)
    (nd ndN : Nat) (hnd : 96 + ndN ≤ nd)
    (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hno : (ConLecheX86.F2.Prove.F11.nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders")) :
    (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_of") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hinf
  exact H_rok_ec T hk nd ndN hnd hal hno hpb

theorem fieldsOfEC_placed3 {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro]
    (H_rok_ec : RokEC) (T : ConLecheX86.F2.Prove.F11.TierI)
    (nd ndN : Nat) (hnd : 96 + ndN ≤ nd)
    (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hno : (ConLecheX86.F2.Prove.F11.nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders")) :
    (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_of") :=
  fieldsOfEC_of_infix (ro := ro) H_rok_ec T ConLecheX86.F2.Compose.Placed3.inf3_ib_class_fields_of
    nd ndN hnd hal hno hpb

end ConLecheX86.F2.Compose.Supply.OfEdges
