import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.PartStructEtaCertM
import ConLecheX86.F2.Prove.F7.G7aEtaStated
import ConLecheX86.F2.Compose.Closed.BrdTopM
import ConLecheX86.F2.Compose.Closed.RecEtaTeleOutMDis

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F7 (KnotMeets armC structEtaFullC structEtaExpandC)

namespace ConLecheX86.F2.Compose.Supply.StructEtaCertMDis

local notation "KVM" => ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV

theorem structEtaCert_c3M_closed [XHost]
    [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (n : Nat)
    (hK : KnotMeets (KVM M V.WL) V.Knot n) :
    (armC (KVM M V.WL) V.Knot ConLecheX86.Model.M3c.structEtaCertHF2 n).Meets 0
      (Kraken.Labels.label! "struct_eta_cert") :=
  ConLecheX86.F2.Compose.Supply.PartStructEtaCertM.structEtaCert_c3M
    (fun W K => ConLecheX86.F2.Prove.F7.G7aEtaStated.struct_eta_full_meets W K)
    ConLecheX86.F2.Compose.Closed.BrdTopM.flkl_c3M
    ConLecheX86.F2.Compose.RecEtaTeleMDis.recEtaTeleOut_c3M_closed M hM V n hK

end ConLecheX86.F2.Compose.Supply.StructEtaCertMDis
