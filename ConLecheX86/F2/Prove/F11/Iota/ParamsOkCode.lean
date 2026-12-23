import ConLecheX86Text.F2
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.Iota.ParamsOkCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOk

open_if_ns ConLecheX86.Prove.F11.Iota.ParamsOk
/-- `ib_params_ok__tele:` (5 instructions). -/
def b2 : Program := ⸨prog|
ib_params_ok__tele:
  cmpb $7, (%r15,%rax,4)
  jne ib_params_ok__teled
  addq $1, %rdx
  movl 8(%r15,%rax,4), %eax
  jmp ib_params_ok__tele⸩

/-- `ib_params_ok__teled:` (4 instructions). -/
def b3 : Program := ⸨prog|
ib_params_ok__teled:
  cmpb $3, (%r15,%rax,4)
  jne ib_params_ok__type_next
  cmpq %rdx, %rsi
  ja ib_params_ok__no⸩

def code : Program := ConLecheX86.Prove.F11.Iota.ParamsOk.b0 ++ ConLecheX86.Prove.F11.Iota.ParamsOk.b1 ++ b2 ++ b3 ++ ConLecheX86.Prove.F11.Iota.ParamsOk.b4 ++ ConLecheX86.Prove.F11.Iota.ParamsOk.b5 ++ ConLecheX86.Prove.F11.Iota.ParamsOk.b6 ++ ConLecheX86.Prove.F11.Iota.ParamsOk.b7 ++ ConLecheX86.Prove.F11.Iota.ParamsOk.b8

end ConLecheX86.F2.Prove.F11.Iota.ParamsOk
