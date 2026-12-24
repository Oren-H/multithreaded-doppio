import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.PosMPaid
import ConLecheX86.F2.Compose.Closed.NckC3MPaid
import ConLecheX86.F2.Compose.Closed.FieldSortsC3MPaid
import ConLecheX86.F2.Compose.Closed.Inst1TierMClosed
import ConLecheX86.F2.Compose.Supply.RappCycleClosed
import ConLecheX86.F2.Compose.Supply.HpsAtPClosed
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.PosMClosed

theorem pos_c3M

    : ∀ (M : LMap) {Lb : Nat}, M.Is Lb →
      ∀ (V : Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
        ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
        ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") :=
  ConLecheX86.F2.Compose.Closed.PosMPaid.pos_c3M_rel
    @ConLecheX86.F2.Compose.Closed.NckC3MPaid.nest_occ_closed_wholeM
    @ConLecheX86.F2.Compose.Closed.NckC3MPaid.instLPXK_c3M
    @ConLecheX86.F2.Compose.Closed.FieldSortsC3MPaid.fieldSortsG_c3M
    (by
      intro _ _ M Lb hM V hwh hin hdq
      exact (ConLecheX86.F2.Compose.Closed.NckC3MPaid.nest_all_paid  M hM V hwh hin hdq).2.2.1)
    (@ConLecheX86.F2.Compose.Closed.Inst1TierMClosed.stmtInst1TierM_closed ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Supply.RappCycleClosed.h_rapp_closed

end ConLecheX86.F2.Compose.Closed.PosMClosed

/-! The fit: `pos_c3M` in the place of `hps_at`'s binder `pos_c3M`. -/
example :=
  ConLecheX86.F2.Compose.Supply.HpsAtPClosed.hps_at
    (pos_c3M := ConLecheX86.F2.Compose.Closed.PosMClosed.pos_c3M )
