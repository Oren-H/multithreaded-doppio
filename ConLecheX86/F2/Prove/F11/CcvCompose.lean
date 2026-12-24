import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.F2.Prove.F9.CheckConstantValText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11

variable (T : TierI) [XHost]

theorem ccvIC_meets (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) {nc : Nat}
    (hnc : ccvNeed ≤ nc) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k)
    (hF : ∀ cap, (CcvI.envFindW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (CcvI.litShapeW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (CcvI.inferW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (CcvI.ensureSortW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ccvIC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvIC_of_WR T K hlb hf hnc fun cap =>
    ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal.check_constant_val_meets (T.toCcvR K hlb hf cap) hk (hF cap)
      (hLS cap) (hND cap) (hH cap) (hFi cap) (hN cap) (hA cap) (hR cap) (hI cap) (hE cap)

end ConLecheX86.F2.Prove.F11
