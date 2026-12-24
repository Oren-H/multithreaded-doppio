import ConLecheX86.Prove.Store.FixMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable [XHost]

def LitCell (S lr : BitVec 64) : SepProp := (S + 704#64) ↦₆₄ lr

/-- The word `S_LIT_RES` stands for M1's literal flags (`Store.natRes`, `Store.strRes`). -/
def LitResOK (st : Store) (lr : BitVec 64) : Prop :=
  (fld lr 0 1 = 1 ↔ st.natRes = true) ∧ (fld lr 1 1 = 1 ↔ st.strRes.1 = true) ∧
    (fld lr 2 1 = 1 ↔ st.strRes.2 = true)

/-- The value of a list of little-endian 64-bit limbs. -/
def limbVal : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * limbVal ws

/-! ## Makers of one fixed node, tail-jumping to `st_gen_fix` -/

namespace MkSort

end MkSort

namespace MkConst

end MkConst

namespace MkFVar
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  idx : Nat
  ty : Nat

/-- `st_mk_fvar(idx, ty)`: the handle of `fvar idx ty` (`idx` any 64-bit value, `ty` an expression handle). -/
def mkFVarC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeE x.ty).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.idx ∧ t.regs.rsi.toBitVec.toNat = x.ty
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkFVar x.idx x.ty) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkFVar

namespace MkNatLit

end MkNatLit

namespace MkStrLit

end MkStrLit

/-! ## Makers of one variable chunk, tail-jumping to `st_gen_var` -/

namespace MkBigNat

end MkBigNat

namespace InternStr

end InternStr

end ConLecheX86.Prove.Store
