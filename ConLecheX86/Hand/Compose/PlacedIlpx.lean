import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.Prove.F5c.ILPXCode2
import ConLecheX86.Hand.Prove.F5c.ILPXCode2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf inf_l inf_r)

namespace ConLecheX86.Hand.Compose.PlacedIlpx

set_option maxRecDepth 100000 in
/-- `inst_lparams_x.s`'s program is a part of the code. -/
theorem inf3_inst_lparams_x : ConLecheX86.Text.Version26.fn.inst_lparams_x <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

/-- The program of `ILPXCode2` is placed in the host of a checked call of the code. -/
theorem ilpx_placed [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ∃ k, XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k :=
  HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) (f := ConLecheX86.Hand.Prove.F5c.ILPXCode2.code)
    (by rw [ConLecheX86.Hand.Prove.F5c.ILPXCode2.code_eq_text]; exact inf3_inst_lparams_x)

end ConLecheX86.Hand.Compose.PlacedIlpx
