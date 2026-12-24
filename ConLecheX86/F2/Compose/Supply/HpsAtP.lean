import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.Model (EnvV KnotH RState)
open ConLecheX86.Model.Ind (IndCtx)

namespace ConLecheX86.F2.Compose.Supply.HpsAtP

theorem ctors_at
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL)
    (ctors_closedM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] (P : MapAt) (n : Nat),
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC
          (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors") := by
  intro _ _ P n _k hk nd hnd
  exact ctors_closedM (ro := ConLecheX86.Text.Version30.rodata) P.M (viewsAt P.M P.Lw P.is n) (knotFns_at P n)
    hk nd hnd

theorem pos_at
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL)
    (pos_c3M : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ (V : ConLecheX86.F2.Compose.Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
        ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
        ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] (P : MapAt) (n : Nat),
    ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
      T = ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n) →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := by
  intro _ _ P n
  exact pos_c3M P.M P.is (viewsAt P.M P.Lw P.is n) (knotFns_at P n)

theorem hps_at
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL)
    (ctors_closedM : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors"))
    (pos_c3M : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ (V : ConLecheX86.F2.Compose.Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
        ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
        ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (hps_atM : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ (V : ConLecheX86.F2.Compose.Views),
      (∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
        ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
        {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
        (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity")) →
      ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
        (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, SepProp.NoRO
          (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
        W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
        K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K →
        I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I →
        ∀ np : Nat, 656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
        (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE W)
          (ConLecheX86.Prove.F11.Drv.PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
          ConLecheX86.Prove.F11.Drv.TailPL
          (ConLecheX86.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
          (Kraken.Labels.label! "ib_check_block_pass")) :
    ∀ (P : MapAt) (n : Nat),
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView P.M (viewsAt P.M P.Lw P.is n).WL)
      (_hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).K)
      (_hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).I), ∀ np : Nat,
      656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W)
        (ConLecheX86.Prove.F11.Drv.PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
        ConLecheX86.Prove.F11.Drv.TailPL
        (ConLecheX86.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass") := by
  intro P n
  exact hps_atM P.M P.is (viewsAt P.M P.Lw P.is n) (knotFns_at P n)
    (ctors_at knotFns_at @ctors_closedM P n) (pos_at knotFns_at pos_c3M P n)

end ConLecheX86.F2.Compose.Supply.HpsAtP
