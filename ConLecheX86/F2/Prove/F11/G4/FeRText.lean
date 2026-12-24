import ConLecheX86.F2.Prove.F11.G4.PartFeR
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P3.FeR

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3 ConLecheX86.Prove.F11.G4.P3.FeR
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR
variable [XHost] (T : TierI)

theorem code_eq_textF2 : code = ConLecheX86.Text.F2.fn.ib_class_fe_r := by rfl

theorem ib_class_fe_r_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fe_r k) (nd : Nat)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcm : (crecMakeIC T CR nd).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ovlPushICN T CR nd).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (feRC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fe_r") :=
  feR_meets_code T (code_eq_textF2 ▸ hk) nd CR halloc hcm hop

end ConLecheX86.F2.Prove.F11.G4.P3.FeR
