import ConLecheX86Text.Version26
import ConLecheX86.Hand.Prove.Lvl.LlqLift
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.EquivTopText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Lvl.LlqT ConLecheX86.Hand.Prove.Lvl.LlqLaw ConLecheX86.Hand.Prove.Lvl.LlqLift

namespace ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

variable [XHost]

/-- **`lvl_leq_split` at `llqT V`** from its six callees at `V`. -/
theorem split_llq {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k) {V : Tables2}
    (hsimp : (ConLecheX86.F2.Prove.Lvl.LvlC.simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.Lvl.LvlC.splitC (llqT V)).Meets 0 (Kraken.Labels.label! "lvl_leq_split") :=
  ConLecheX86.F2.Prove.Lvl.Leq.lvl_leq_split_meets hk (simpC_llq hsimp) (lvlSubstMC_llq hsubst)
    (mkLZeroVC_llq hzero) (mkLSuccVC_llq hsucc) (mkLMaxVC_llq hmax) (mkLIMaxVC_llq himax)

/-- **`lvl_leq` at `llqT V`** from its six callees at `V`. -/
theorem leq_llq {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k) {V : Tables2}
    (hsimp : (ConLecheX86.F2.Prove.Lvl.LvlC.simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (llqT V)).Meets 0 (Kraken.Labels.label! "lvl_leq") :=
  ConLecheX86.F2.Prove.Lvl.Leq.lvl_leq_meets hk (simpC_llq hsimp) (lvlSubstMC_llq hsubst)
    (mkLZeroVC_llq hzero) (mkLSuccVC_llq hsucc) (mkLMaxVC_llq hmax) (mkLIMaxVC_llq himax)

/-- **`lvl_equiv` at `llqT V`** from `lvl_simplify` at `V` and `lvl_leq_split` at `llqT V`. -/
theorem equiv_llq {V : Tables2} {kl k : Nat} (hkl : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl) (hk : XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k)
    (hget : ConLecheX86.Prove.Kept.leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get"))
    (hput : ConLecheX86.Prove.Kept.leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put"))
    (hsimp : (ConLecheX86.F2.Prove.Lvl.LvlC.simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsplit : (ConLecheX86.F2.Prove.Lvl.LvlC.splitC (llqT V)).Meets 0 (Kraken.Labels.label! "lvl_leq_split")) :
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (llqT V)).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
  ConLecheX86.F2.Prove.Lvl.Equiv.lvl_equiv_meets hk hget hput (ConLecheX86.F2.Prove.Lvl.Leq.simpR_of_leqText hkl (simpC_llq hsimp))
    (ConLecheX86.F2.Prove.Lvl.Leq.form_of_leqText hkl) hsplit

end ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
