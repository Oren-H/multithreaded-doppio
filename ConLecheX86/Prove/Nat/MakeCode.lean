import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Node1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.Make

/-- `nat_make:` (8 instructions). -/
def b0 : Program := ⸨prog|
nat_make:
  subq $8, %rsp
  testq %rsi, %rsi
  je nat_make__zero
  cmpq $1, %rsi
  je nat_make__one
  callq st_mk_bignat
  addq $8, %rsp
  retq⸩

/-- `nat_make__one:` (4 instructions). -/
def b1 : Program := ⸨prog|
nat_make__one:
  movq (%rdi), %rdi
  callq st_mk_natlit
  addq $8, %rsp
  retq⸩

/-- `nat_make__zero:` (4 instructions). -/
def b2 : Program := ⸨prog|
nat_make__zero:
  xorl %edi, %edi
  callq st_mk_natlit
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Node1.fn.nat_make := by rfl

end ConLecheX86.Prove.Nat.Make
