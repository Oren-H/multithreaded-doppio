import ConLecheX86.F2.Prove.F9.UcGo
import ConLecheX86.Hand.F2.Prove.F9.R2.UcMiss
import ConLecheX86.Hand.F2.Prove.F9.R2.UcMark
import ConLecheX86.Hand.F2.Prove.F9.R2.UcSecond
import ConLecheX86.Hand.F2.Prove.F9.R2.PartUcGo
import ConLecheX86.Hand.F2.Prove.F9.R2.UcCompound
import ConLecheX86.Hand.F2.Prove.F9.R2.UcC3
import ConLecheX86.Hand.F2.Prove.F9.R2.UcM3
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Uc.R2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

/-- **`uc_go` meets `ucGoC`**, from the six regions. `hk` places the text; every region is proved at the same
placement. The one remaining region argument has exactly the shape of the `Regions` field. -/
theorem uc_go_meets_of_six {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k) (ans : Handle → Option Bool)
    : (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go") :=
  uc_go_meets_of (k := k)
    { entry := fun x R ra t => Part156.r_entry hk ans x R ra t
      compound := fun x R ra t v => UcCompound.r_compound hk ans x R ra t v
      miss := fun x hc R ra t v => r_miss hk ans x hc R ra t v
      prj := fun x R ra t v aws => r_prj hk ans x R ra t v aws
      second := fun x hc R ra t v aws => r_second hk ans x hc R ra t v aws
      mark := fun x R ra t v aws => r_mark hk ans x R ra t v aws
      c3 := fun x R ra t v => UcC3.r_c3 hk ans x R ra t v
      m3 := fun x hc R ra t v => r_m3 hk ans x hc R ra t v }

end ConLecheX86.F2.Prove.F9.Uc.R2
