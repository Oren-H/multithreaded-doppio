import AsmRead
import ConLecheX86Text.Version26
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Prove.F11.G2.SumCtorR1
import ConLecheX86.Prove.F11.G2.SumCtorR2
import ConLecheX86.Prove.F11.G2.SumCtorR3
import ConLecheX86.Prove.F11.G2.SumCtorR4
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.F2.Prove.F11.CcvBridgeEText

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.F11Edges.Ccv

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11 (TierI CcvFactsR)
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed)

variable [XHost]

theorem ccvE_supply (T : TierI) (K : ColdI T.core) (hlb : Store → Handle → Bool)
    (hf : CcvFactsR T K hlb) {nc : Nat} (hnc : ccvNeed ≤ nc) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.check_constant_val k)
    (hF : ∀ cap, (CcvI.envFindW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (CcvI.litShapeW (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (CcvI.inferW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (CcvI.ensureSortW (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ConLecheX86.F2.Prove.F11.ccvEC_meets T K hlb hf hnc hk hF hLS hND hH hFi hN hA hR hI hE

end ConLecheX86.F2.Compose.F11Edges.Ccv
