import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Prove.F9.ArmsCode2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal

open_if_ns ConLecheX86.Prove.F9.Arms.CheckConstantVal ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove
variable [XHost] (T : CcvI)

/-- `names_first` over the tier's layout, from its contract over the arms' cells. -/
theorem namesFirstW_ofR (A : ArmsIR) (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (namesFirstCR A).Meets d l) :
    (CcvI.namesFirstWR (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

theorem check_constant_val_meetsK {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.check_constant_val k)
    (hF : T.envFindW.Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : T.litShapeW.Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : T.lpsNodupW.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : T.hlbW.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : T.namesFirstWR.Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : T.namesConstsWR.Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : T.allLPW.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : T.resolveWR.Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : T.inferW.Meets 0 (Kraken.Labels.label! "infer"))
    (hE : T.ensureSortW.Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ccvWK T).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvW_meets_code T (Code.ccv_infix hk) hF hLS hND hH hFi hN hA hR hI hE

theorem check_constant_val_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.check_constant_val k)
    (hF : T.envFindW.Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : T.litShapeW.Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : T.lpsNodupW.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : T.hlbW.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : T.namesFirstWR.Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : T.namesConstsWR.Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : T.allLPW.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : T.resolveWR.Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : T.inferW.Meets 0 (Kraken.Labels.label! "infer"))
    (hE : T.ensureSortW.Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    T.ccvWR.Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvWR_ofK T (check_constant_val_meetsK T hk hF hLS hND hH hFi hN hA hR hI hE)

theorem ccv_meets_decl (A : ArmsIR) (hFL : FvLiftR A) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.check_constant_val k)
    (hF : (envFindCR A).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : (litShapeCR A).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : (lpsNodupCR A).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ccvCR A).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvC_of_WR A hFL (check_constant_val_meets (A.toCcv hFL) hk (envFindW_ofR A hFL hF) (litShapeW_ofR A hFL hLS)
    (lpsNodupW_ofR A hFL hND) (hlbW_ofR A hFL hH) (namesFirstW_ofR A hFL hFi) (namesConstsW_ofR A hFL hN) (allLPW_ofR A hFL hA) (resolveW_ofR A hFL hR) (inferW_ofR A hFL hI)
    (ensureSortW_ofR A hFL hE))

theorem ccv_meets_declK (A : ArmsIR) (hFL : FvLiftR A) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.check_constant_val k)
    (hF : (envFindCR A).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : (litShapeCR A).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : (lpsNodupCR A).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvCK_of_WK A hFL (check_constant_val_meetsK (A.toCcv hFL) hk (envFindW_ofR A hFL hF) (litShapeW_ofR A hFL hLS)
    (lpsNodupW_ofR A hFL hND) (hlbW_ofR A hFL hH) (namesFirstW_ofR A hFL hFi) (namesConstsW_ofR A hFL hN) (allLPW_ofR A hFL hA) (resolveW_ofR A hFL hR) (inferW_ofR A hFL hI)
    (ensureSortW_ofR A hFL hE))

end ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal
