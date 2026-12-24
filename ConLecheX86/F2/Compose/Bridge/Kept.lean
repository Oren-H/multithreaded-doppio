import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Kept.PutClosedText
import ConLecheX86.F2.Prove.Kept.TypeGetText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView}
variable [XHost] {L2 : ConLecheX86.Model.Lim2}

theorem typeGetK_meets {k kx : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_type_get k)
    (hkx : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_get kx)
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more"))
    (hf1 : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK V (fun fe e h => probeU fe e .infer h) ng).Meets 0
      (Kraken.Labels.label! "kr_type_get") :=
  typeGetK_of_meets K F hng
    (ConLecheX86.F2.Prove.Kept.TypeGet.kr_type_get_meets_f2 hk
      (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_f2 hkx hfx hmore) hl hf1)

theorem xGetK_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_get k)
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xGetK V xProbe ng).Meets 0 (Kraken.Labels.label! "kr_x_get") :=
  xGetK_of_meets K F hng (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_f2 hk hfx hmore)

theorem xPutK_meets {k kf kr : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put k)
    (hf : XInfixAt ConLecheX86.Text.Version29.fn.kr_fresh kf) (hr : XInfixAt ConLecheX86.Text.Version29.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 72 ≤ np) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xPutK V
      (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
        (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put") :=
  xPutK_of_meets K F L hn (ConLecheX86.F2.Prove.Kept.XPut.kr_x_put_closed_f2 hk hf hr hl hfx)

theorem typePutK_meets_of {k kx kf kr : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_type_put k)
    (hx : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put kx)
    (hf : XInfixAt ConLecheX86.Text.Version29.fn.kr_fresh kf) (hr : XInfixAt ConLecheX86.Text.Version29.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hf1 : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m")) {np : Nat}
    (hof : ConLecheX86.F2.Prove.Kept.TypePut.typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put") →
      (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
        (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
        (Kraken.Labels.label! "kr_type_put")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
      (Kraken.Labels.label! "kr_type_put") :=
  hof (ConLecheX86.F2.Prove.Kept.TypePut.kr_type_put_closed_f2 hk hx hf hr hl hfx hf1)

theorem typePutK_meets {k kx kf kr : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_type_put k)
    (hx : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put kx)
    (hf : XInfixAt ConLecheX86.Text.Version29.fn.kr_fresh kf) (hr : XInfixAt ConLecheX86.Text.Version29.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hf1 : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 72 ≤ np) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
      (Kraken.Labels.label! "kr_type_put") :=
  typePutK_meets_of hk hx hf hr hl hfx hf1 (typePutK_of_meets K F L hn)

end ConLecheX86.F2.Compose.Bridge.Kept
