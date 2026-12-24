import ConLecheX86.F2.Prove.Nat.FromDec
import ConLecheX86.F2.Prove.Nat.FromDecCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.FromDec

open ConLecheX86 ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (LimbCells Digits maxNat)
open ConLecheX86.Prove.Nat.FromDec (dv sl Bs bs_length bs_get byte_at Cut frameTop FrameOK any_base any_step peel frame_of_entry with_rd ult_false ult_true toNat_ofNat_lt ofNat_sub_ofNat add_ofNat_succ canon_nil acc_step dv_bound mul_fit chunk_val take_split dv_step dv_sl_lt dv_of_zeros sl_full sl_succ sl_length take_sl sl_self sl_digits zeros_succ dv_zeros dv_lt dv_append dv_snoc dv_cons lt_2_64_of_19)
variable [XHost]

theorem nat_from_dec_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_from_dec k) (dg : Nat)
    (hdg : dg + 32 < 2 ^ 64) (hmul : ConLecheX86.Prove.Nat.Mul1Add.mulIPC.Meets dg (Kraken.Labels.label! "nat_mul1add"))
    (hmk : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    fromDecC.Meets (dg + 32) (Kraken.Labels.label! "nat_from_dec") :=
  from_dec_meets_code (code_eq_text_f2 ▸ hk) dg hdg hmul hmk hnl

end ConLecheX86.F2.Prove.Nat.FromDec
