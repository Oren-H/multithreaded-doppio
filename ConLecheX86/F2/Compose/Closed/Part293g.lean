import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.MemberFlagsCheck
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.Env.EnvFindTableText
import ConLecheX86.F2.Prove.Lvl.ZeronessMeetsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind (IndCtx)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.Part293g

abbrev BfMeetsF2 : Prop :=
  ∀ {σ : Type} [IndCtx σ] [XHost] {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_block_flags_check k →
    ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") →
    ConLecheX86.Prove.F11.Drv.MemberFlagsCheck.mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check") →
    ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") →
    (ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC (σ := σ)).Meets 0
      (Kraken.Labels.label! "ib_block_flags_check")

theorem ib_block_flags_check_closed
    (bf_meets : BfMeetsF2)
    [XHost] {code ro : Program} [HostOf code ro]
    (P_ib_member_flags_check : ConLecheX86.Text.F2.fn.ib_member_flags_check <:+: code)
    (P_env_find_table : ConLecheX86.Text.F2.fn.env_find_table <:+: code)
    (P_lvl_zeroness : ConLecheX86.Text.Version26.fn.lvl_zeroness <:+: code)
    {σ : Type} [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_flags_check k) :
    (ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC (σ := σ)).Meets 0
      (Kraken.Labels.label! "ib_block_flags_check") := by
  obtain ⟨k_mf, h_mf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_member_flags_check
  obtain ⟨k_eft, h_eft⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_env_find_table
  obtain ⟨k_lz, h_lz⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_zeroness
  exact bf_meets hk
    (ConLecheX86.F2.Prove.Lvl.Zeroness.lvl_zeroness_meets h_lz)
    (ConLecheX86.F2.Prove.F11.Drv.MemberFlagsCheck.ib_member_flags_check_meets h_mf)
    (ConLecheX86.F2.Prove.Env.FindTable.env_find_table_meets h_eft)

end ConLecheX86.F2.Compose.Closed.Part293g
