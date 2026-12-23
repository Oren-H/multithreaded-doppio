import ConLecheX86.F2.Compose.Supply.CbProdM
import ConLecheX86.F2.Compose.Supply.FlagsTie
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CbFlMClosed

theorem cb_flM_closed {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {code ro : Program}
    {V : ConLecheX86.F2.Compose.Views}
    (t_fl : ConLecheX86.Text.F2.fn.ib_flags_at <:+: code) :
    ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (_hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView ntb).Meets 0
        (Kraken.Labels.label! "ib_flags_at") :=
  ConLecheX86.F2.Compose.Supply.CbProdM.cb_flM (M := M) (ro := ro) (V := V)
    ConLecheX86.F2.Compose.Supply.Part229.flags_proj_g_of_field t_fl

end ConLecheX86.F2.Compose.Supply.CbFlMClosed
