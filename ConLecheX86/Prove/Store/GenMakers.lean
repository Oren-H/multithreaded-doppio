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
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  u : Nat

/-- `st_mk_sort(u)`: the handle of `sort u` (`u` a level handle). -/
def mkSortC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ t.regs.rdi.toBitVec.toNat = x.u
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkSort x.u) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkSort

namespace MkConst
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  n : Nat
  us : Nat

/-- `st_mk_const(n, us)`: the handle of `const n us` (`n` a name handle, `us` a level-list handle). The text
reads the name's declaration word (`cmpl $0, 16(%r15,%rdi,8)`) for the header's `F_NRES`: `DeclWordOK`. -/
def mkConstC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ DeclWordOK x.st x.img.ws ∧ (x.st.decodeN x.n).isSome ∧
    (x.st.decodeLs x.us).isSome ∧ t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.us
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkConst x.n x.us) x.img x.g [2, 3] t s
  ends _ t a s := MakerEnds t a s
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
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  v : Nat
  lr : BitVec 64

/-- `st_mk_natlit(v)`: the handle of the literal `v < 2^64` (`v` = `rdi`, any 64-bit value). -/
def mkNatLitC : Contract Args where
  pre x t := (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr
  args x t := GenImgsOK x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rdi.toBitVec.toNat = x.v
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkNatLit x.v) x.img x.g [2] t s ∗ LitCell t.regs.r14.toBitVec x.lr
  ends _ t a s := MakerEnds t a s
end MkNatLit

namespace MkStrLit
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  s : Nat
  lr : BitVec 64

/-- `st_mk_strlit(s)`: the handle of the string literal of the string node `s`. -/
def mkStrLitC : Contract Args where
  pre x t := (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr
  args x t := GenImgsOK x.st x.img x.g ∧ LitResOK x.st x.lr ∧ (x.st.decodeS x.s).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkStrLit x.s) x.img x.g [2] t s ∗ LitCell t.regs.r14.toBitVec x.lr
  ends _ t a s := MakerEnds t a s
end MkStrLit

/-! ## Makers of one variable chunk, tail-jumping to `st_gen_var` -/

namespace MkBigNat
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  /-- The caller's `k` little-endian limbs at `rdi`. -/
  ls : List (BitVec 64)
  lr : BitVec 64

/-- `st_mk_bignat(ptr, k)`: the handle of the literal whose `k` limbs are at `[ptr, ptr + 8k)` (read only).
Any limb list: the text gives up on `k < 2`, `k ≥ 2^32` or a zero top limb. -/
def mkBigNatC : Contract Args where
  pre x t := ((StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr) ∗ (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)
  args x t := GenImgsOK x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rsi.toBitVec.toNat = x.ls.length
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec (8 * x.ls.length)
  post x t s := (GenMadePost (x.st.mkNatLit (limbVal x.ls)) x.img x.g [2] t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
    (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)
  ends _ t a s := MakerEnds t a s
end MkBigNat

namespace InternStr
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  /-- The string, and the caller's `len` bytes at `rdi` (its UTF-8 bytes). -/
  x : String
  bs : List (BitVec 8)

/-- `st_intern_str(ptr, len)`: the handle of the string node of `x`, whose UTF-8 bytes are at `[ptr, ptr + len)`
(read only). -/
def internStrC : Contract Args where
  pre x t := (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.bs)
  args x t := GenImgsOK x.st x.img x.g ∧ x.bs = (utf8Bytes x.x).map UInt8.toBitVec ∧
    t.regs.rsi.toBitVec.toNat = x.bs.length
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec x.bs.length
  post x t s := GenMadePost (x.st.internS x.x) x.img x.g [] t s ∗ (t.regs.rdi.toBitVec ↦ᵣ x.bs)
  ends _ t a s := MakerEnds t a s
end InternStr

end ConLecheX86.Prove.Store
