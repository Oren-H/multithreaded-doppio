import ConLecheX86.F2.Prove.F7.PiResidual
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.IotaB.PiRes

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB
open ConLecheX86.Prove.F7.Whnf (wpS_ent area_split40 FrameCells frame_rel FrameS ret_mem_b t_of_s sub40_toNat
  end_any zext32)
open ConLecheX86.Prove.F7.IotaB.PiRes (buf_split3 rangeArg rangeArg_len rangeArg_base buf_split_at buf_live
  range_facts range_acc forall_kids tag_eq7 tag_ne7 tag_eq1 tag_ne1 bv_ne top_eq len_eq)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pi_residual := by rfl

variable (V : KView) [XHost]

theorem pi_residual_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pi_residual k) {ndr : Nat}
    (hpol : Mdl.InstRevPolicyF2)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (piResidualK V (ndr + 48)).Meets 0 (Kraken.Labels.label! "pi_residual") :=
  pi_residual_meets_code V (code_eq_text ▸ hk) hpol hir

end ConLecheX86.F2.Prove.F7.IotaB.PiRes
