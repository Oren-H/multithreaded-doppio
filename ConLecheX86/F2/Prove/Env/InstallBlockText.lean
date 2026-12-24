import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.LitRes ConLecheX86.F2.Prove.Env.Block

namespace ConLecheX86.F2.Prove.Env.InstallBlock

open_if_ns ConLecheX86.Prove.Env.InstallBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.Env.InstallBlock

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_install_block := by rfl

variable [XHost]

theorem env_install_block_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hlit : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets dg (Kraken.Labels.label! "env_lit_res")) :
    blockMC.Meets (dg + 16) (Kraken.Labels.label! "env_install_block") :=
  blockM_meets_code (code_eq_text ▸ hk) hdg hlit

end ConLecheX86.F2.Prove.Env.InstallBlock
