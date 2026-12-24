import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax1
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.LeqByc
import ConLecheX86.F2.Prove.Lvl.LeqFnText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC)

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

variable [XHost]

theorem regions {k : Nat} (hk : XInfixAt code k) {V : Tables2} [HasLlq V] (cs : Callees V) : Regions V where
  entry n x R ra t := r_entry hk n x R ra t
  top n x R ra t σ img vi := r_top hk n x R ra t σ img vi
  rest c n hrec x R ra t σ img vi := by
    cases c
    · exact r_rest_pp hk cs n hrec x R ra t σ img vi
    · exact r_rest_pz hk cs n hrec x R ra t σ img vi
    · exact r_rest_zp hk cs n hrec x R ra t σ img vi
    · exact r_rest_sl hk cs n hrec x R ra t σ img vi
    · exact r_rest_sr hk cs n hrec x R ra t σ img vi
    · exact r_rest_ml hk cs n hrec x R ra t σ img vi
    · exact r_rest_rm hk cs n hrec x R ra t σ img vi
    · exact r_rest_ii hk cs n hrec x R ra t σ img vi
    · exact r_rest_ir hk cs n hrec x R ra t σ img vi
  r1 c n hrec x R ra t σ img vi := by
    cases c
    · exact r_r1_c1 hk cs n hrec x R ra t σ img vi
    · exact r_r1_c2 hk cs n hrec x R ra t σ img vi
    · exact r_r1_c3 hk cs n hrec x R ra t σ img vi
    · exact r_r1_c4 hk cs n hrec x R ra t σ img vi
    · exact r_r1_c5 hk cs n hrec x R ra t σ img vi
    · exact r_r1_c6 hk cs n hrec x R ra t σ img vi
    · exact r_r1_cn hk cs n hrec x R ra t σ img vi
  byc n hrec x R ra t σ img vi := r_byc hk cs n hrec x R ra t σ img vi

theorem lvl_leq_core_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.lvl_leq k) {V : Tables2} [HasLlq V]
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core") :=
  lvl_leq_core_meets_of hk (regions (code_at hk) ⟨hsimp, hsubst, hzero, hsucc, hmax, himax⟩)

end ConLecheX86.F2.Prove.Lvl.Leq
