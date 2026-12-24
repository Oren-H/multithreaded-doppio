import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenVar

open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove
set_option linter.unusedSectionVars false
variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.st_gen_var := by rfl

/-- **`st_gen_var` meets `genVarC`.** The code the reader reads from the text's `st_gen_var.s`, placed anywhere
in any host program, meets `genVarC` (second form of the store): for every store image that stands for an M1 store
(`StoreImgOK2`), every T_GEN image that stands for its T_GEN part (`GenOKx`, `PayloadOK2`) and every variable-size
node `v` (a big natural literal, a level list, a string) whose candidate chunk is written at the arena's top, an even
unit (`CandOK`), with room for it in units, the call returns with the System V registers kept and `rax` = the handle
`h` with `Store.intern2 v = some (h, st')`, the images of `st'` in memory (old arena units kept, T_GEN's base and size
kept, the cache word of a new big literal zero, the pad fact at the placement); or it ends at `cl_exhausted` (T_GEN at
its load limit) with the caller's frame unchanged. No hypothesis beyond the placement of the code: `st_gen_var` calls
nothing. -/
theorem st_gen_var_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_var k) :
    genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var") :=
  st_gen_var_meets_code (code_eq_text ▸ hk)

/-- **`st_gen_var`, with T_APP's limit and count kept.** -/
theorem st_gen_var_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_var k) :
    genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var") :=
  st_gen_var_room_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.GenVar
