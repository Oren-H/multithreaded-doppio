import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCodeText
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLeche (IndFlags Level)
variable {σ : Type} [IndCtx σ]
variable [XHost]

open ConLecheX86.F2.Prove.Lvl.Zeroness (zC) in
open ConLecheX86.Prove.F11.Drv.MemberFlagsCheck (mfC) in
/-- **`ib_block_flags_check` meets `bfC` at every placement of the pinned text**. -/
theorem ib_block_flags_check_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_flags_check k)
    (hz : zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hm : mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check"))
    (he : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table")) :
    (bfC (σ := σ)).Meets 0 (Kraken.Labels.label! "ib_block_flags_check") :=
  bf_meets_code (by
    rw [ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code_eq_text,
      ← ConLecheX86.Compose.CutTieC3.F11Drv1_ib_block_flags_check_c3,
      ← ConLecheX86.F2.Tie.Checker5_ib_block_flags_check_f2]
    exact hk) hz hm he

end ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
