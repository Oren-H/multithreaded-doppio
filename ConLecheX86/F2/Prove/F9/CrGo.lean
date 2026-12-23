import ConLecheX86.F2.Prove.F9.CrGoCompose
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Prove.F9.CrM3
import ConLecheX86.F2.Prove.F9.CrFind
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

/-- **Every region of `cr_go`'s table** (`cr_go`'s and `cr_go_set`'s cuts), for a ghost whose calls (on handles
below `x.h`) meet `crGoBelowX ans x.h` and `crGoSetBelowX ans x.h`, given `cr_find`, `cr_names` and the regions of
the cuts `.compound v`, `.c3 v`, `.mark v aws f`. -/
theorem cr_go_regions {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool)
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find"))
    (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hcomp : ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go") →
      ∀ v, (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.compound v))
    (hc3 : ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go") →
      ∀ v, (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.c3 v))
    (hmark : ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) v aws f,
      (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.mark v aws f)) :
    ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go") →
      (crGoSetBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go_set") →
      ∀ i, (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) i :=
  fun x R ra t hc hcs i =>
    match i with
    | .entry => r_entry hk ans x hc hf hn hl R ra t
    | .compound v => hcomp x R ra t hc v
    | .miss v => r_miss hk ans x hc hf R ra t v
    | .second v aws f => r_second hk ans x hc R ra t v aws f
    | .mark v aws f => hmark x R ra t v aws f
    | .c3 v => hc3 x R ra t hc v
    | .m3 v => r_m3 hk ans x hcs R ra t v
    | .set => r_set hk ans x hc hf hn hl R ra t
    | .k1 v aws f => r_k1 hk ans x hcs R ra t v aws f

/-- **`cr_go` meets `crGoX ans`** on every host that holds the code of `consts_resolve.s` (`CrCode.code`) at any
placement `k`, given that `cr_find` meets `crFindX`, `cr_names` meets `crNamesX`, and the regions of the cuts
`.compound v` (for every ghost whose recursive calls meet `crGoBelowX ans x.h`), `.c3 v` (the same) and
`.mark v aws f`. -/
theorem cr_go_meets_of {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool)
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find"))
    (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hcomp : ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go") →
      ∀ v, (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.compound v))
    (hc3 : ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go") →
      ∀ v, (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.c3 v))
    (hmark : ∀ (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) v aws f,
      (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.mark v aws f)) :
    (crGoX ans).Meets 0 (Kraken.Labels.label! "cr_go") :=
  crGo_meets_of_regions ans (cr_go_regions hk ans hf hn hl hcomp hc3 hmark)

end ConLecheX86.F2.Prove.F9.Cr
