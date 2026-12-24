import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Closed.StepSpine
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Closed.ib_pi_binders
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Closed.NestC3PlacedM

/-- **The producers this file names**. -/
structure Callees : Prop where
  structUsedLater : ∀ {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (σ : Type) [ConLecheX86.Model.Ind.IndCtx σ],
    (ConLecheX86.F2.Prove.F11.G0.structUsedLaterC σ).Meets 0 (Kraken.Labels.label! "ib_struct_used_later")
  acceptKeep : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k →
    ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in") →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.NestSt.acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group")

/-- Row `c3nest:hsu` at the map. The statement names the tier's context only. -/
theorem hsu_cM (H : Callees) {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) (V : Views) :
    (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ ConLecheX86.Model.RState
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") :=
  @Callees.structUsedLater H ro _ _ ConLecheX86.Model.RState (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I

theorem hsl_cM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") :=
  ConLecheX86.F2.Compose.Closed.StepSpine.spine_len_closed_c3 (ro := ro)

/-- Row `c3nest:hsf` at the map. `spine_fill` meets `spineFillG` at every tier, at the placement of `spine`. -/
theorem hsf_cM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) (V : Views) :
    (ConLecheX86.F2.Prove.F11.G2.spineFillG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "spine_fill") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_spine
  exact ConLecheX86.F2.Compose.Bridge.B24.spine_fill_meetsG hk

theorem hki_cM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_state
  exact ConLecheX86.F2.Prove.F11.NestSt.ib_key_in_meets hk

/-- Row `c3nest:hag` at the map: the accept group at the map's tier, from `hki` and `ib_alloc`. -/
theorem hag_cM (H : Callees) {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) (V : Views) :
    (ConLecheX86.F2.Prove.F11.NestSt.acceptKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_accept_group") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_state
  exact H.acceptKeep (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk (hki_cM (ro := ro))
    (ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ro))

/-- Row `c3nest:hpb` at the map. The statement names the tier's context only. -/
theorem hpb_cM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) (V : Views) :
    (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ ConLecheX86.Model.RState
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I).Meets 0 (Kraken.Labels.label! "ib_pi_binders") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_pi_binders
  exact @ConLecheX86.F2.Compose.Closed.ib_pi_binders_closed _ ConLecheX86.Model.RState
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I _ hk

end ConLecheX86.F2.Compose.Closed.NestC3PlacedM
