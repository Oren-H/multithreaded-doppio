import ConLecheX86.F2.Prove.F9.PinRO.Eqll2
import ConLecheX86.F2.Prove.F9.PinEqText

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (node_of_decodeL node_of_decodeLs pack_lo32)
open ConLecheX86.F2.Prove.F9.PinEq.Eql (setz_val beq_bv beq_n any2 any_absorb ret_mem below8 sub_sub8
  toNat_subk ce_rsp ac_eq not_ult rd_tag2 rd_tag2q rd_lp2 rd_fields2)
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe (p_retX p_exhX)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eqll

open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eqll ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove
variable [XHost]

theorem pin_eqll_meetsX {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.pin_eq k)
    (hl : (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinEq.RO.eqlC).Meets 0 (Kraken.Labels.label! "pin_eql")) :
    (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll") :=
  pin_eqll_meetsX_code (code_eq_text ▸ hk) hl

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eqll
