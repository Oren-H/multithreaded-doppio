import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.KeptGet
import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.Prove.Kept.WcorePut
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.Kept.XGet

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView}
variable [XHost] {L2 : ConLecheX86.Model.Lim2}

theorem typeGetK_meets {k kx : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_type_get k)
    (hkx : XInfixAt ConLecheX86.Text.F2.fn.kr_x_get kx)
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (ng : Nat) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK V (fun fe e h => probeU fe e .infer h) ng).Meets 0
      (Kraken.Labels.label! "kr_type_get") :=
  typeGetK_of_meets K F ng
    (ConLecheX86.F2.Prove.Kept.TypeGet.kr_type_get_meets_f2 hk
      (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_f2 hkx hl) hl)

theorem xGetK_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_x_get k)
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (ng : Nat) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xGetK V xProbe ng).Meets 0 (Kraken.Labels.label! "kr_x_get") :=
  xGetK_of_meets K F ng (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_f2 hk hl)

theorem xPutK_meets {k kf kr : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.kr_x_put k)
    (hf : XInfixAt ConLecheX86.Text.Version9.fn.kr_fresh kf) (hr : XInfixAt ConLecheX86.Text.Version9.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 48 ≤ np) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xPutK V
      (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
        (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put") :=
  xPutK_of_meets K F L hn (ConLecheX86.F2.Prove.Kept.XPut.kr_x_put_closed_f2 hk hf hr hl)

theorem typePutK_meets_of {k kx kf kr : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_type_put k)
    (hx : XInfixAt ConLecheX86.Text.Version9.fn.kr_x_put kx)
    (hf : XInfixAt ConLecheX86.Text.Version9.fn.kr_fresh kf) (hr : XInfixAt ConLecheX86.Text.Version9.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) {np : Nat}
    (hof : ConLecheX86.F2.Prove.Kept.TypePut.typePutCJ.Meets 48 (Kraken.Labels.label! "kr_type_put") →
      (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
        (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
        (Kraken.Labels.label! "kr_type_put")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
      (Kraken.Labels.label! "kr_type_put") :=
  hof (ConLecheX86.F2.Prove.Kept.TypePut.kr_type_put_closed_f2 hk hx hf hr hl)

theorem typePutK_meets {k kx kf kr : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_type_put k)
    (hx : XInfixAt ConLecheX86.Text.Version9.fn.kr_x_put kx)
    (hf : XInfixAt ConLecheX86.Text.Version9.fn.kr_fresh kf) (hr : XInfixAt ConLecheX86.Text.Version9.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 48 ≤ np) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
      (Kraken.Labels.label! "kr_type_put") :=
  typePutK_meets_of hk hx hf hr hl (typePutK_of_meets K F L hn)

end ConLecheX86.F2.Compose.Bridge.Kept
