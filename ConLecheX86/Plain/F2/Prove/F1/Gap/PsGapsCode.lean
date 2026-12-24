import X86WP.Mech.Contract
import X86WP.Mech.Rules
import Kraken.X64.Parser

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F1.Gap

/-- Every line that is left goes to `pg_line`. -/
def gcode : Program := ⸨prog|
ps_plain__gaps:
  cmpq 32(%rsp), %rbx
  je ps_plain__done
  movq %rbx, %rdi
  xorl %esi, %esi
  callq pg_line
  movq %rdx, %rbx
  jmp ps_plain__gaps
⸩

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
