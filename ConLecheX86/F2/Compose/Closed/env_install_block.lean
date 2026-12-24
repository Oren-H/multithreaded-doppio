import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.Env.InstallBlockVText
import ConLecheX86.F2.Prove.Env.LitResText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech

namespace ConLecheX86.F2.Compose.Closed

theorem env_install_block_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_env_lit_res : ConLecheX86.Text.Version26.fn.env_lit_res <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k) :
    ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block") := by
  obtain ⟨_, h_env_lit_res⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_env_lit_res
  exact ConLecheX86.F2.Prove.Env.InstallBlock.env_install_block_meets_view hk (by omega)
    (ConLecheX86.F2.Prove.Env.LitRes.env_lit_res_meets h_env_lit_res)

end ConLecheX86.F2.Compose.Closed
