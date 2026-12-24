import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.CD
import ConLecheX86.F2.Prove.F11.Blk.Install
import ConLecheX86.F2.Prove.F11.G4.P2Major
import ConLecheX86.F2.Compose.Bridge.LeafAbsA
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Bridge.InstPisWith
import ConLecheX86.F2.Prove.F11.Blk.InstallText
import ConLecheX86.F2.Prove.F11.G4.P2MajorText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.CDClosed

variable [XHost]

section Install

open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.F2.Prove.F11.Blk

theorem ib_install_prefix_closed
    (f_env_install_block : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.env_install_block k →
      ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16
        (Kraken.Labels.label! "env_install_block"))
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (Bg : ConLecheX86.F2.Prove.F11.Blk.InstBridge W) (nd nc : Nat) (hnc : 64 + nc ≤ nd)
    {k k_cm k_eb : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k)
    (p_ib_crec_make : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k_cm)
    (p_env_install_block : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k_eb)
    (hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN
        (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0
      (Kraken.Labels.label! "ovl_pop_to")) :
    (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC W K I hI hN nd).Meets 0
      (Kraken.Labels.label! "ib_install_prefix") :=
  ConLecheX86.F2.Compose.Closed.CD.ib_install_prefix_closed_of
    (fun hk' W' K' I' hI' hN' Bg' nd' nc' hnc' hPT' hCM1' hEB' =>
      ConLecheX86.F2.Prove.F11.Blk.IPfx.ib_install_prefix_meets hk' W' K' I' hI' hN' Bg' nd' nc' hnc' hPT' hCM1' hEB')
    f_env_install_block W K I hI hN Bg nd nc hnc hk p_ib_crec_make p_env_install_block hPT

end Install

end ConLecheX86.F2.Compose.Closed.CDClosed
