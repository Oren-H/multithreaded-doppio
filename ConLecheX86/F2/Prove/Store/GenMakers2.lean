import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkBigNat

open ConLecheX86.Prove.Store.MkBigNat

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  /-- The caller's `k` little-endian limbs at `rdi`. -/
  ls : List (BitVec 64)
  lr : BitVec 64

def mkBigNatC : Contract Args where
  pre x t := ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr) ∗ (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rsi.toBitVec.toNat = x.ls.length
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec (8 * x.ls.length)
  post x t s := (GenMadePost2 (x.st.mkNatLitC2 (limbVal x.ls)) x.img x.g [2]
      (placeU x.img.top (.e (.natLit (limbVal x.ls)))) t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
    (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkBigNat

namespace ConLecheX86.F2.Prove.Store.MkSort

open ConLecheX86.Prove.Store.MkSort

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  u : Nat

def mkSortC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ t.regs.rdi.toBitVec.toNat = x.u
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkSort2 x.u) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkSort

namespace ConLecheX86.F2.Prove.Store.MkConst

open ConLecheX86.Prove.Store.MkConst

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  n : Nat
  us : Nat

def mkConstC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ DeclWordOK2 x.st x.img.us ∧ (x.st.decodeN x.n).isSome ∧
    (x.st.decodeLs x.us).isSome ∧ t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.us
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkConst2 x.n x.us) x.img x.g [2, 3] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkConst

namespace ConLecheX86.F2.Prove.Store.MkFVar

open ConLecheX86.Prove.Store.MkFVar

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  idx : Nat
  ty : Nat

def mkFVarC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeE x.ty).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.idx ∧ t.regs.rsi.toBitVec.toNat = x.ty
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkFVar2 x.idx x.ty) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

/-- `st_mk_fvar_n(idx, ty)`, the entry behind the door: the number fits its field (`idx < 2^32`) and may be a name; the
model is `mkFVarN2`, the rest is `mkFVarC`. -/
def mkFVarNC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ x.idx < 2 ^ 32 ∧ (x.st.decodeE x.ty).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.idx ∧ t.regs.rsi.toBitVec.toNat = x.ty
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkFVarN2 x.idx x.ty) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkFVar

namespace ConLecheX86.F2.Prove.Store.MkNatLit

open ConLecheX86.Prove.Store.MkNatLit

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  v : Nat
  lr : BitVec 64

def mkNatLitC : Contract Args where
  pre x t := (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rdi.toBitVec.toNat = x.v
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkNatLitC2 x.v) x.img x.g [2] s.regs.rax.toBitVec.toNat t s ∗
    LitCell t.regs.r14.toBitVec x.lr
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkNatLit

namespace ConLecheX86.F2.Prove.Store.MkStrLit

open ConLecheX86.Prove.Store.MkStrLit

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  s : Nat
  lr : BitVec 64

def mkStrLitC : Contract Args where
  pre x t := (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ (x.st.decodeS x.s).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkStrLit2 x.s) x.img x.g [2] s.regs.rax.toBitVec.toNat t s ∗
    LitCell t.regs.r14.toBitVec x.lr
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkStrLit

namespace ConLecheX86.F2.Prove.Store.InternStr

open ConLecheX86.Prove.Store.InternStr

variable [XHost]

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  /-- The string, and the caller's `len` bytes at `rdi` (its UTF-8 bytes). -/
  x : String
  bs : List (BitVec 8)

def internStrC : Contract Args where
  pre x t := (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.bs)
  args x t := GenImgsOK2 x.st x.img x.g ∧ x.bs = (utf8Bytes x.x).map UInt8.toBitVec ∧
    t.regs.rsi.toBitVec.toNat = x.bs.length
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec x.bs.length
  post x t s := GenMadePost2 (x.st.internSC2 x.x) x.img x.g [] (placeU x.img.top (.s x.x)) t s ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.bs)
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.InternStr

namespace ConLecheX86.F2.Prove.Store.InternBytes

open X86WP.Mech

variable [XHost]

/-- The ghost values of a call of `st_intern_str` on any byte string: `b` in place of the string of
`InternStr.Args`. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  /-- The byte string, and the caller's `len` bytes at `rdi`. -/
  b : ByteArray
  bs : List (BitVec 8)

/-- `st_intern_str(ptr, len)` on ANY byte string: its code hashes, compares and copies bytes and never decodes. The
model is `internBC2`, the STRING node of the bytes (`bytesNode`); otherwise `InternStr.internStrC`. -/
def internBytesC : Contract Args where
  pre x t := (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.bs)
  args x t := GenImgsOK2 x.st x.img x.g ∧ x.bs = x.b.data.toList.map UInt8.toBitVec ∧
    t.regs.rsi.toBitVec.toNat = x.bs.length
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec x.bs.length
  post x t s := GenMadePost2 (x.st.internBC2 x.b) x.img x.g [] (placeU x.img.top (bytesNode x.b)) t s ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.bs)
  ends _ t a s := MakerEnds t a s

/-- The string contract is the byte contract at the string's UTF-8 bytes. -/
theorem internStrC_of_bytes {d : Nat} {e : Int64} (h : internBytesC.Meets d e) :
    InternStr.internStrC.Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  have hp : ∀ t s, internBytesC.post ⟨x.st, x.img, x.g, x.x.toUTF8, x.bs⟩ t s = InternStr.internStrC.post x t s := by
    intro t s
    show GenMadePost2 (x.st.internC2 (bytesNode x.x.toUTF8)) _ _ _ (placeU _ (bytesNode x.x.toUTF8)) _ _ ∗ _ = _
    rw [ConLecheX86.Link.bytesNode_toUTF8]
    rfl
  refine eventually_weaken _ _ _ _ (fun st hs => ?_)
    (h ⟨x.st, x.img, x.g, x.x.toUTF8, x.bs⟩ R ra t hcall hargs hacc hstk)
  unfold Contract.Outcome at hs ⊢
  rw [hp] at hs
  exact hs

end ConLecheX86.F2.Prove.Store.InternBytes
