import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F11.G0.AllocText

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.G0.Alloc

open X86WP X86WP.Mech

variable [XHost]

theorem ib_alloc_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k) :
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") := by
  rw [ConLecheX86.F2.Tie.Checker5_ib_alloc_f2, ConLecheX86.Compose.CutTieC3.F11G0_1_ib_alloc_c3] at hk
  exact ConLecheX86.Prove.F11.G0.Alloc.ib_alloc_meets hk

end ConLecheX86.F2.Prove.F11.G0.Alloc
