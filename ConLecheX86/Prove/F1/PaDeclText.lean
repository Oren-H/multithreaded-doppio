import ConLecheX86.Prove.F1.PaDecl
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.Exit ConLeche.Frontend
open ConLecheX86.Prove.F1 (end_mem bytesU Bnd Look below_of bnd_of cell_word)
open ConLecheX86.Model.Renum

namespace ConLecheX86.Prove.F1.PaDecl

open ConLecheX86.Prove.F1.Apply
variable [XHost]

/-- Behind the routine's return: eight instructions that no run reaches. -/
def codeEnd : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  xorl %eax, %eax
  xorl %eax, %eax⸩

omit [XHost] in
/-- The blocks, and the end that no run reaches, are the reader's reading of the pinned text. -/
theorem code_eq_text : code ++ codeEnd = ConLecheX86.Text.Version30.fn.pa_decl := by rfl

/-- **`pa_decl`, the pinned text**, placed anywhere in any host program, meets `declC`, when `pa_lps` and `pa_push` meet theirs. -/
theorem pa_decl_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pa_decl k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) : declC.Meets 48 (Kraken.Labels.label! "pa_decl") :=
  pa_decl_meets_code (XInfixAt.append_left (code_eq_text ▸ hk)) hlps hpush

end ConLecheX86.Prove.F1.PaDecl
