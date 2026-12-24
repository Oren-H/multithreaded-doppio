import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Compose.F11Edges.PartBound
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.BoundM

variable [XHost]

theorem bound_atM {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (h_ib_flags_at_closed : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors"))
    (nB : Nat) (hnB : ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB) :
    (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
      ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound") := by
  obtain ⟨_, p_bound⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_bound
  obtain ⟨_, p_ctors⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_ctors
  obtain ⟨_, p_flags⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_flags_at
  exact ConLecheX86.F2.Compose.F11Edges.PartBound.edge_ib_check_block_tail__ib_check_boundE
    (fun T _ hk nd' => h_ib_flags_at_closed T hk nd')
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    p_bound nB p_flags (f_ib_check_ctors p_ctors nB hnB)

theorem h_bound_atM {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (h_ib_flags_at_closed : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors")) :
    ∀ nB : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB →
      (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound") :=
  fun nB hnB => bound_atM (ro := ro) h_ib_flags_at_closed M V f_ib_check_ctors nB hnB

end ConLecheX86.F2.Compose.Supply.BoundM
