import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.LargeElim

open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of zclass zclass_eq_zero_iff)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_large_elim_allowed := by rfl

variable {σ : Type} [IndCtx σ]
variable [XHost]

/-- **`ib_large_elim_allowed` meets its contract** (`leC`), at its place in the reader's reading of the pinned
file, relative to `lvl_zeroness`'s `zC`. -/
theorem ib_large_elim_allowed_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_large_elim_allowed k)
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    (leC (σ := σ)).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed") :=
  le_meets_code (code_eq_text ▸ hk) hz

end ConLecheX86.F2.Prove.F11.LargeElim
