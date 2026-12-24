import ConLecheX86.F2.Prove.F11.Iota.PartsAt
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)
variable [XHost] (T : TierI) (L : EnvLink T.V)

/-- **`ib_iota_parts_at` meets `iotaPartsAtL`** in the final theorem's form (the pinned text placed, the nine callees
in their call forms), the region still to land (`plp`) given at the theorem's `nd`. -/
theorem ib_iota_parts_at_meets_of {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_at k)
    (n0 n3 n1 n2 n4 n5 n6 n7 n8 : Nat)
    (hal : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hll : (mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hbv : (mkBVarK T n3).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hilp : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n4).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hsp : (stripPisKW T n5).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hil : (instLiftXK T L n6).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hsl : (spineLenK T n7).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T n8).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hPlp : ∀ (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (us : List Handle)
      (A : BitVec 64),
      (cuts T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8)))))))) a R ra t).Region
        ((iotaPartsAtLL T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8)))))))))
          |>.Outcome 0 a R ra t) (.plp g us A)) :
    (iotaPartsAtL T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8))))))))).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_at") :=
  meets_of_nine T L (F2.Prove.F11.Iota.IotaPartsAtB.code_eq_text ▸ hk) _ n0 n1 n3 n4 n5 n6 n7 n8
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hal hll hbv hilp hsp hil hsl hsf hPlp

end ConLecheX86.F2.Prove.F11.Iota.PA
