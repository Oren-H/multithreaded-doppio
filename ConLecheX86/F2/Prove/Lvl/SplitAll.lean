import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.Split

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC)
open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

namespace ConLecheX86.F2.Prove.Lvl.Leq

/-- The text of `lvl_leq.s` followed by the text of `lvl_leq_split.s`. -/
def leqText : Program :=
  ConLecheX86.Text.Version14.fn.lvl_leq ++ ConLecheX86.Text.Version14.fn.lvl_leq_split

variable [XHost]

/-- **`lvl_leq_split` meets `splitC`**, given the contracts of `lvl_simplify`, `lvl_subst_m` and the four level makers. -/
theorem lvl_leq_split_meets {k : Nat} (hk : XInfixAt leqText k) {V : Tables2} [HasLlq V]
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split") :=
  Split.lvl_leq_split_meets_of (XInfixAt.append_right hk)
    (lvl_leq_core_meets (XInfixAt.append_left hk) hsimp hsubst hzero hsucc hmax himax) hsimp hsubst hzero hsucc

/-- **`lvl_leq` meets `leqC`**, given the same callees. -/
theorem lvl_leq_meets {k : Nat} (hk : XInfixAt leqText k) {V : Tables2} [HasLlq V]
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (leqC V).Meets 0 (Kraken.Labels.label! "lvl_leq") :=
  lvl_leq_meets_of (XInfixAt.append_left hk) hsimp
    (lvl_leq_split_meets hk hsimp hsubst hzero hsucc hmax himax)

end ConLecheX86.F2.Prove.Lvl.Leq
