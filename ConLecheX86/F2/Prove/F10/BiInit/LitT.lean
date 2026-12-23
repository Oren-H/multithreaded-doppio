import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit

variable [XHost]

/-- **The contract of `bi_init`, with the literal word** `lr` at `S_LIT_RES` (read only by `st_mk_natlit`): the cells
of `biInitC T` and `LitCell S lr`; the store's literal flags are those of `lr`. -/
def biInitLitC (T : BiTabs) (lr : BitVec 64) : Contract (Args T) where
  pre x t := (biInitC T).pre x t ∗ LitCell t.regs.r14.toBitVec lr
  args x t := (biInitC T).args x t ∧ LitResOK x.st lr
  acc x t := (biInitC T).acc x t
  post x t s := (biInitC T).post x t s ∗ LitCell t.regs.r14.toBitVec lr
  ends x t a s := (biInitC T).ends x t a s

end ConLecheX86.F2.Prove.F10.BiInit
