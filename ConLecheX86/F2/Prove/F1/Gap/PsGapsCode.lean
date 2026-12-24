import X86WP.Mech.Contract
import X86WP.Mech.Rules
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F1.Gap

/-- Every line that is left goes to `pg_line`. -/
def gcode : Program := ⸨prog|
ps_lines__gaps:
  cmpq 32(%rsp), %rbx
  je ps_lines__done
  movq %rbx, %rdi
  xorl %esi, %esi
  callq pg_line
  movq %rdx, %rbx
  jmp ps_lines__gaps
⸩

end ConLecheX86.F2.Prove.F1.Gap
