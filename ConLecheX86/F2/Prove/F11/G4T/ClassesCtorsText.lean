import ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtorsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code code_eq_text)
variable (T : TierI) [XHost]

theorem classes_ctors_meets_of_regions {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_classes_ctors k)
    (nd nO nF nA nI nP : Nat)
    (hnd : 160 + max nO (max nF (max nA (max (16 + nI) (nP + 48)))) ≤ nd)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (_hms : MinorSlot.minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot"))
    (_hop : (openPisEC T nO).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfo : (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nF).Meets 0 (Kraken.Labels.label! "ib_class_fields_of"))
    (hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nA).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree"))
    (L : F2.Prove.F11.Leaf.EnvLink T.V)
    (hct : (ConLecheX86.F2.Prove.F11.G4T.FSpec.ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hFd : FiltdRegion T L k nd) :
    (classesCtorsC T L nd).Meets 0 (Kraken.Labels.label! "ib_classes_ctors") := by
  have hk' : XInfixAt code k := code_eq_text ▸ hk
  have h160 : 160 ≤ nd := by omega
  have h176 : 176 + nI ≤ nd := by omega
  have h208 : 208 + nP ≤ nd := by omega
  have hnF : 160 + nF ≤ nd := by omega
  have hnA : 160 + nA ≤ nd := by omega
  exact cc_meets_regions T L nd (entry_region T hk' L nd h160 halloc) (cls_region T hk' L nd h160 halloc)
    (ctor_region T hk' L nd h160 halloc) (filt_region T hk' L nd) hFd
    (join_region T L hk' hnF hnA hfo halloc hfa
      (joinB_region T hk' L nd nI h176 hct (joinC_region T L hk' nd nP h208 hip)))

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
