import ConLecheX86.F2.Prove.F11.Blk.Install
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IPfx

open_if_ns ConLecheX86.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk
variable [XHost]

omit [XHost] in
theorem code_eq_text2 : ConLecheX86.Prove.F11.Blk.IPfx.code = ConLecheX86.Text.F2.fn.ib_install_prefix := by rfl

theorem ib_install_prefix_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k)
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState) (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (Bg : InstBridge W) (nd nc : Nat) (hnc : 64 + nc ≤ nd)
    (hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (hCM1 : crecMakeEnvC.Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hEB : F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block")) :
    (installPrefixIC W K I hI hN nd).Meets 0 (Kraken.Labels.label! "ib_install_prefix") :=
  ipfx_meets_code W K I hI hN nd (code_eq_text2 ▸ hk) Bg nc hnc hPT hCM1 hEB

end ConLecheX86.F2.Prove.F11.Blk.IPfx
