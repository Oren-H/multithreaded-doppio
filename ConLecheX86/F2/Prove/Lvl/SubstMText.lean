import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Lvl.SubstMBaseText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.F2.Prove.Lvl.Subst (kid_lt kidHdr lnode tag8 tagNe8 noLP_ne20 and512 lo_half0 rd32 eq32 any_of step_refl
  substLW_noLP substLW_param toNat_sub_lit u32Of_lt setW_ofNat split8)

namespace ConLecheX86.F2.Prove.Lvl.SubstM

variable [XHost]

theorem lvl_subst_m_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m") := by
  rw [← code_eq_text] at hk
  exact lvl_subst_m_meets_code hk.append_left V (goMC_meets_code hk.append_right V hmks hmkm hmki)

end ConLecheX86.F2.Prove.Lvl.SubstM
