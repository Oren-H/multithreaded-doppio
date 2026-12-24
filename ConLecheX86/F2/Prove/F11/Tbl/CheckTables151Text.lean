import ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
import ConLecheX86.F2.Prove.F11.Tbl.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTables151

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux (allM_cons_true allM_nil hlb_run halves_getD tq_split lo_putW and_ne)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr (live_ent hdrD_of_ent bit8_toNat hi16_toNat hi16_eq_iff hi16_shr liveNm_ext)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151 (TQes tqes_of Frame W frame7 wpS_ent ro_rd frame_weak any_frame any_absorb flag0 lo32_putW)
open ConLecheX86.Prove.F11.Tbl.CheckTablesTail81 (exitS_ent81 flag2_81 lo32_put81 u_eq81 sat81w_ge sat81w_inc sat81w_lt)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
variable [XHost] (T : TierI)

theorem ib_check_tables_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_tables k) (nd : Nat)
    (hlp : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hhl : (F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hef : (envFindK T nd).Meets 0 (Kraken.Labels.label! "env_find"))
    (het : (envFindTableK T nd).Meets 0 (Kraken.Labels.label! "env_find_table")) :
    (checkTablesC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tables") :=
  ct_meets_code T (code_eq_text ▸ hk) nd hlp hcr hhl hef het

end ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
