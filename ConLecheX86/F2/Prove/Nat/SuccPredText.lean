import ConLecheX86.F2.Prove.Nat.SuccPred
import ConLecheX86.F2.Prove.Nat.SuccPredCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.SuccPred

open ConLecheX86 ConLecheX86.Pilot
open ConLecheX86.Prove.Nat.SuccPred (take_split add_one sub_one size_le natAddOwnC natAddOwn_meets natSubOwnC
  natSubOwn_meets wpS_pure push_rd)
open ConLecheX86.Prove.Nat.Node (LimbCells)
open ConLecheX86.F2.Prove.Nat.View (bit11_set32 bit11_clr32 limbsAt limbsAt_length arena_limbs slice_rd2)
variable [XHost]

/-- **`nat_succ` meets `succC`**: for the handle `h` of a live natural
literal `n` of a store whose images are in memory, and a limb space `L` of fewer than `2^53` words, the call returns
with the System V registers kept and `rax` the handle of `mkNatLitC2 (n + 1)` (the image of M1's `mkNatLit`; the
store grown, the pad at `litPad`, the limb space's words any, its length kept), with `natSizeBytes (n + 1) ≤
maxNatSize`; or it gives up in the one give-up form (`cl_exhausted`, `cl_reject`), the caller's frame kept. -/
theorem nat_succ_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    Node.succC.Meets (dg + 16) (Kraken.Labels.label! "nat_succ") :=
  succ_meets_code (code_eq_text ▸ hk) dg hdg hview hadd hmake hnl

/-- **`nat_pred` meets `predC`**: for a live natural literal `n ≥ 1`,
`rax` is the handle of `mkNatLitC2 (n - 1)`; or the one give-up form (`cl_exhausted`), the caller's frame kept. -/
theorem nat_pred_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hsub : ConLecheX86.Prove.Nat.Sub.natSubC.Meets dg (Kraken.Labels.label! "nat_sub"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    Node.predC.Meets (dg + 16) (Kraken.Labels.label! "nat_pred") :=
  pred_meets_code (code_eq_text ▸ hk) dg hdg hview hsub hmake hnl

end ConLecheX86.F2.Prove.Nat.SuccPred
