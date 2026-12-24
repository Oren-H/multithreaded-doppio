import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Supply.PartRecEtaCertM
import ConLecheX86.F2.Prove.F7.StepIotaRecM
import ConLecheX86.F2.Compose.Closed.RecEtaTeleOutMDis
import ConLecheX86.F2.Prove.F11.Strict.Defeq
import ConLecheX86.F2.Prove.Head.KnotLaw

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F7 (KnotMeets KnotBelow armC)
open ConLecheX86.F2.Compose.Supply.PartRecEtaCertM (PrepareMajorM IotaRecM)

namespace ConLecheX86.F2.Compose.Supply.RecEtaCertMDis

local notation "KVM" => ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV

theorem iotaRec_c3M_closed [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : LMap) (V : Views) (oI : ConLecheX86.F2.Compose.IotaRecOutM M V) (hpm : PrepareMajorM M V) :
    IotaRecM M V :=
  ConLecheX86.F2.Compose.Supply.PartRecEtaCertM.iotaRec_c3M
    (fun M V {k} hk oI n hb hpm hf hsf hsl =>
      ConLecheX86.F2.Prove.F7.StepIotaRecM.iotaRecM_meets M V hk oI n hb hpm hf hsf hsl)
    M V oI hpm

end ConLecheX86.F2.Compose.Supply.RecEtaCertMDis
