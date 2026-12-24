import ConLecheX86.Prove.F11.Drv.MemberFlagsSpec
import ConLecheX86Text.F2
import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.LargeElimText

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.PartEF

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind (IndCtx)

variable [XHost]

/-! ## The block's flag check -/

/-! ## The large-elimination test -/

theorem ib_large_elim_allowed_closed {σ : Type} [IndCtx σ]
    (f_lvl_zeroness : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.Version30.fn.lvl_zeroness k →
      ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    {k k_z : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_large_elim_allowed k)
    (p_lvl_zeroness : XInfixAt ConLecheX86.Text.Version30.fn.lvl_zeroness k_z) :
    (ConLecheX86.F2.Prove.F11.LargeElim.leC (σ := σ)).Meets 0
      (Kraken.Labels.label! "ib_large_elim_allowed") :=
  ConLecheX86.F2.Prove.F11.LargeElim.ib_large_elim_allowed_meets hk (f_lvl_zeroness p_lvl_zeroness)

end ConLecheX86.F2.Compose.Closed.PartEF
