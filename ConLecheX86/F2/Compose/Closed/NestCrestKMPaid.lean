import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.NestCrestKM
import ConLecheX86.F2.Compose.Closed.Part277f
import ConLecheX86.F2.Compose.Supply.RappCycleClosed
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NestCrestKMPaid

theorem h_rfv_closed : ConLecheX86.F2.Compose.Closed.NestCrestK.StmtRfvClosedPlaced :=
  @ConLecheX86.F2.Compose.Closed.Part277f.ib_replace_fvars_closed_placed

theorem hcr_c3M (h_inst1M : ∀ {ro : Program}, ConLecheX86.F2.Compose.Closed.NestCrestKM.StmtInst1TierM ro) :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : Views),
      (ConLecheX86.F2.Prove.F11.Nest.ncrKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "ib_nest_crest") := by
  intro ro _ _ M Lb hM V
  exact ConLecheX86.F2.Compose.Closed.NestCrestKM.hcr_c3M (ro := ro) (@h_inst1M ro)
    @ConLecheX86.F2.Compose.Supply.RappCycleClosed.h_rapp_closed h_rfv_closed M hM V

end ConLecheX86.F2.Compose.Closed.NestCrestKMPaid
