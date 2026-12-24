import ConLecheX86.F2.Prove.F11.Blk.MemberCounts
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32)

namespace ConLecheX86.F2.Prove.F11.Blk.MC

open Kraken.X64.Parser

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_member_counts := by rfl

end ConLecheX86.F2.Prove.F11.Blk.MC

namespace ConLecheX86.F2.Prove.F11.Blk

variable {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] [X86WP.XHost]

theorem ib_member_counts_meets {k : Nat}
    (hk : X86WP.XInfixAt ConLecheX86.Text.F2.fn.ib_member_counts k) :
    (ConLecheX86.F2.Prove.F11.Blk.memberCountsC σ).Meets 0 (Kraken.Labels.label! "ib_member_counts") :=
  MC.meets_code (MC.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.Blk
