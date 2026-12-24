import ConLecheX86.F2.Prove.F9.CrGoCompose
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Prove.F9.CrProj
import ConLecheX86.F2.Prove.F9.CrM3
import ConLecheX86.F2.Prove.F9.CrFind
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrOver
import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable [XHost]

theorem cr_go_regions {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool)
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find"))
    (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) :
    ∀ (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      MeetsW (crGoBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go") →
      MeetsW (crGoSetBelowX ans x.h) (FullC ans) 0 (Kraken.Labels.label! "cr_go_set") →
      ∀ i, (cuts ans x R ra t).Region (OutC ans x R ra t) i :=
  fun x R ra t hc hcs i =>
    match i with
    | .entry => r_entry hk ans x hc hf hn hl R ra t
    | .compound v => r_compound hk ans x R ra t v
    | .over v => r_over hk look ans x R ra t v
    | .miss v nst => r_miss hk ans x hc R ra t v nst
    | .proj v nst => r_proj hk ans x hf R ra t v nst
    | .second v nst f => r_second hk ans x hc R ra t v nst f
    | .mark v nst f => r_mark hk ans x R ra t v nst f
    | .c3 v => r_c3 hk ans x R ra t v
    | .over3 v => r_over3 hk look ans x R ra t v
    | .m3 v nst => r_m3 hk ans x hcs R ra t v nst
    | .set => r_set hk ans x hc hf hn hl R ra t
    | .k1 v nst f => r_k1 hk ans x hcs R ra t v nst f

theorem cr_go_meets_of {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool)
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find"))
    (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) :
    MeetsW (crGoX ans) (FullC ans) 0 (Kraken.Labels.label! "cr_go") :=
  crGo_meets_of_regions ans (cr_go_regions hk ans hf hn hl look)

end ConLecheX86.F2.Prove.F9.Cr
