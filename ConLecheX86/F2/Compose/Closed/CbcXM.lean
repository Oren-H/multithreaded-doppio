import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.FvarDoor
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.Reindex
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.Closed.StepRfv
import ConLecheX86.F2.Compose.Closed.Part277d
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.P4BlockXStated
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G0.FvarRangeText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.CbcXM

theorem ib_replace_fvars_closed_c16 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    {dm : Nat}, 32 ≤ dm → dm < 2 ^ 32 → ∀ (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store)
    (dd : Nat),
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) dm dd := by
  intro _ _ dm h32 hlt i0 st0 dd
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  exact ConLecheX86.F2.Compose.Closed.StepRfv.ib_replace_fvars_closed_c3
    ConLecheX86.F2.Compose.Closed.Part277d.rfv_cycle_callees (ro := ro) h32 hlt i0 st0 dd

theorem ib_check_block_classes_c3X_ofM {ro : Program} {V : Views} (M : LMap)
    (replaceFVarsIC_wholeM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {dm nd : Nat},
      80 ≤ nd → 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      (∀ (fe : ConLecheX86.Model.EnvV)
          (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
          (σ : ConLecheX86.Model.RState),
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
          ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
      (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) dm dd) →
      (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (fvarRangeIC_wholeM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd : Nat}, 112 ≤ nd →
      @ConLecheX86.F2.Compose.Bridge.FvarTwo.FvarDoor _ ConLecheX86.Model.RState T.I →
      (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_class_read") →
      (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
        (Kraken.Labels.label! "ib_class_majors") →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
        (Kraken.Labels.label! "ib_check_block_classes") := by
  intro _ _ L nd hnd hread hmj
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_check_block_classes
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_hlb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar
  obtain ⟨_, h_fr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_fvar_range
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  letI : ConLecheX86.Model.Ind.IndCtx ConLecheX86.Model.RState := (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
  exact ConLecheX86.F2.Prove.F11.G4.P4.XStated.ib_check_block_classes_meetsX
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L hk nd
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al)
    hread
    (replaceFVarsIC_wholeM M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) (dm := 32) (by lia) (by decide)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL)
      (ib_replace_fvars_closed_c16 (ro := ro) (by decide) (by decide)))
    (ConLecheX86.F2.Compose.Bridge.Reindex.hasLooseBVarInK_of_hlbInKV
      (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV_of_readC
        (ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
          (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL).withEnv
          (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL).withEnv)
        (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 h_hlb)))
    (fvarRangeIC_wholeM M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) (by lia)
      (ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarDoor_of h_fr))
    hmj

theorem cbcX_ofM {ro : Program} {V : Views} (M : LMap)
    (replaceFVarsIC_wholeM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {dm nd : Nat},
      80 ≤ nd → 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      (∀ (fe : ConLecheX86.Model.EnvV)
          (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
          (σ : ConLecheX86.Model.RState),
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
          ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
      (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) dm dd) →
      (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (fvarRangeIC_wholeM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd : Nat}, 112 ≤ nd →
      @ConLecheX86.F2.Compose.Bridge.FvarTwo.FvarDoor _ ConLecheX86.Model.RState T.I →
      (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      (∀ nd : Nat, 432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_class_read")) →
      (∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
          (Kraken.Labels.label! "ib_class_majors")) →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes") := by
  intro _ _ hread hmj L nd hnd
  exact ib_check_block_classes_c3X_ofM (ro := ro) (V := V) M replaceFVarsIC_wholeM fvarRangeIC_wholeM L nd
    (by lia) (hread nd hnd) (hmj L nd hnd)

end ConLecheX86.F2.Compose.Closed.CbcXM
