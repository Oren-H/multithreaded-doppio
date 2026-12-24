import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.F2.Prove.F9.CheckConstantValText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack)
open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK NFlagOK ccvNeed CcvArgs)

namespace ConLecheX86.F2.Prove.F11

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
variable (T : TierI)

section E

variable [XHost]

theorem ccvEC_meets (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) {nc : Nat}
    (hnc : ccvNeed ≤ nc) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.check_constant_val k)
    (hF : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.envFindW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.litShapeW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.lpsNodupW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.hlbW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.namesFirstWR (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.namesConstsWR (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.allLPW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.resolveWR (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.inferW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.ensureSortW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvEC_of_W T K hlb hf hnc fun cap =>
    F2.Prove.F9.Arms.CheckConstantVal.check_constant_val_meets (T.toCcvE K hlb hf cap) hk (hF cap)
      (hLS cap) (hND cap) (hH cap) (hFi cap) (hN cap) (hA cap) (hR cap) (hI cap) (hE cap)

end E

end ConLecheX86.F2.Prove.F11
