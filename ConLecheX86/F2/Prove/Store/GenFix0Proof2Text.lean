import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.GenFixCode2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix0

open_if_ns ConLecheX86.Prove.Store.GenFix ConLecheX86.Prove.Store ConLecheX86.Prove
variable [XHost]

theorem st_gen_fix0_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k) :
    genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0") :=
  st_gen_fix0_meets_code (by
    rw [← ConLecheX86.F2.Prove.Store.GenFix.code_eq_text] at hk; exact hk.append_right)

/-- **`st_gen_fix0`, with T_APP's limit and count kept.** -/
theorem st_gen_fix0_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k) :
    genFix0RC.Meets 0 (Kraken.Labels.label! "st_gen_fix0") :=
  st_gen_fix0_room_code (by
    rw [← ConLecheX86.F2.Prove.Store.GenFix.code_eq_text] at hk; exact hk.append_right)

end ConLecheX86.F2.Prove.Store.GenFix0
