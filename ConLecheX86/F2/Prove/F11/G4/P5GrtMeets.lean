import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P5.Grt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

open ConLecheX86.F2.Prove.F11.G4.P5.CodeGrt
open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

/-- **The blocks of `ib_class_gen_rec_ty` meet `grtC T nd`**, relative to the eight callees. -/
theorem grt_meets_code {k : Nat} (hk : XInfixAt code k) (nd nc : Nat) (hnc : nc + 64 ≤ nd)
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nc).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmaj : (P2.majorIC T nc).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hfv : (mkFVarK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nc).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (han : (mkAppNK T nc).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hap : (mkAppK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hct : (closeTeleIC T nc).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    (grtC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty") :=
  grt_meets_of_regions T nd fun a R ra t i => match i with
    | .entry => r_entry T hk nd nc hnc htm hmaj hfv hal a R ra t
    | .cp1 g => r_cp1 T hk nd a R ra t g
    | .cp2 g => r_cp2 T hk nd a R ra t g
    | .tail g => r_tail T hk nd nc hnc hmv han hap hct a R ra t g

/-- **`ib_class_gen_rec_ty` meets `grtC T nd`**: `P5Stated.ib_class_gen_rec_ty_meets`'s
statement. -/
theorem grt_meets_f11gen1 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_rec_ty k)
    (nd nc : Nat) (hnc : nc + 64 ≤ nd)
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nc).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmaj : (P2.majorIC T nc).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hfv : (mkFVarK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nc).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (han : (mkAppNK T nc).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hap : (mkAppK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hct : (closeTeleIC T nc).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    (grtC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty") :=
  grt_meets_code T (code_eq_text ▸ hk) nd nc hnc htm hmaj hfv hal hmv han hap hct

end ConLecheX86.F2.Prove.F11.G4.P5.Grt
