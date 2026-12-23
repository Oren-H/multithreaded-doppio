import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenAcc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.F1.ValBase
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable [XHost]

def GenMadePost (m : Option (Handle × Store)) (img : StoreImg) (g : GenImg) (fw : List Nat)
    (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ g' : GenImg,
    ⌜m = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK st' img' ∧ GenOK st' g' ∧ PayloadOK st' img'.ws ∧
      Grow img img' ∧ g'.base = g.base ∧ g'.lg = g.lg ∧
      (∀ w ∈ fw, Fresh0 img img' s.regs.rax.toBitVec.toNat w)⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g')

/-- The end of every store maker: the checker's one give-up form, at `cl_exhausted`, with the caller's
`rsp`. -/
def MakerEnds (t : MachineData) (a : Int64) (s : MachineData) : Prop :=
  ConLecheX86.Prove.F1.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp

/-- A maker's end from the facts the region proofs hold at the jump to `cl_exhausted`. -/
theorem MakerEnds.of_exh {t s : MachineData} (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s) :
    MakerEnds t (Kraken.Labels.label! "cl_exhausted") s :=
  ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, rfl, hsp⟩

/-- The images every T_GEN maker needs: the store, T_GEN, the payload words. -/
def GenImgsOK (st : Store) (img : StoreImg) (g : GenImg) : Prop :=
  StoreImgOK st img ∧ GenOK st g ∧ PayloadOK st img.ws

/-- The declaration word of every live name node (word 2's low half: `0` = not installed), as M1's `declOf`
says: `st_mk_proj` (and `st_mk_const`) test it with `cmpl $0, 16(%r15,%rdi,8)`. An environment fact. -/
def DeclWordOK (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ h : Handle, (st.decodeN h).isSome → ((ws.getD (h + 2) 0#64).toNat % 2 ^ 32 = 0 ↔ st.declOf h = 0)

/-! ## Makers of one level or name node, tail-jumping to `st_gen_fix` -/

namespace MkLSucc
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  u : Nat

/-- `st_mk_lsucc(u)`: the handle of `succ u`. -/
def mkLSuccC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ t.regs.rdi.toBitVec.toNat = x.u
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkLSucc x.u) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkLSucc

namespace MkLMax
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  u : Nat
  v : Nat

/-- `st_mk_lmax(u, v)`: the handle of `max u v`. -/
def mkLMaxC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ (x.st.decodeL x.v).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkLMax x.u x.v) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkLMax

namespace MkLIMax
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  u : Nat
  v : Nat

/-- `st_mk_limax(u, v)`: the handle of `imax u v`. -/
def mkLIMaxC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ (x.st.decodeL x.v).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkLIMax x.u x.v) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkLIMax

namespace MkLParam
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  n : Nat

/-- `st_mk_lparam(n)`: the handle of `param n` (`n` a name handle). -/
def mkLParamC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeN x.n).isSome ∧ t.regs.rdi.toBitVec.toNat = x.n
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkLParam x.n) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkLParam

namespace MkNStr
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  p : Nat
  s : Nat

/-- `st_mk_nstr(p, s)`: the handle of the name `p.s` (`p` a name handle, `s` a string handle). -/
def mkNStrC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeN x.p).isSome ∧ (x.st.decodeS x.s).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.p ∧ t.regs.rsi.toBitVec.toNat = x.s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkNStr x.p x.s) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkNStr

namespace MkNNum
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  p : Nat
  k : Nat

/-- `st_mk_nnum(p, k)`: the handle of the name `p.k` (`p` a name handle, `k` any 64-bit value). -/
def mkNNumC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeN x.p).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.p ∧ t.regs.rsi.toBitVec.toNat = x.k
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkNNum x.p x.k) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkNNum

/-! ## The level-list maker, tail-jumping to `st_gen_var` -/

namespace MkLList
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  /-- The caller's `k` cells of 32-bit level handles at `rdi`. -/
  hs : List (BitVec 32)

/-- `st_mk_llist(ptr, k)`: the handle of the level list of the `k` handles at `[ptr, ptr + 4k)` (read only;
the cells are the caller's, apart from the store's). -/
def mkLListC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g ∗
    (t.regs.rdi.toBitVec ↦₃₂* x.hs)
  args x t := GenImgsOK x.st x.img x.g ∧ (∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) ∧
    t.regs.rsi.toBitVec.toNat = x.hs.length
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec (4 * x.hs.length)
  post x t s := GenMadePost (x.st.internLs (x.hs.map (·.toNat))) x.img x.g [] t s ∗ (t.regs.rdi.toBitVec ↦₃₂* x.hs)
  ends _ t a s := MakerEnds t a s
end MkLList

/-! ## The two makers with their own probe loop -/

namespace MkLet
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  ty : Nat
  v : Nat
  b : Nat

/-- `st_mk_let(ty, v, b)`: the handle of `letE ty v b`. -/
def mkLetC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ (x.st.decodeE x.ty).isSome ∧ (x.st.decodeE x.v).isSome ∧
    (x.st.decodeE x.b).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.ty ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ t.regs.rdx.toBitVec.toNat = x.b
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkLetE x.ty x.v x.b) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkLet

namespace MkProj
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  sn : Nat
  i : Nat
  e : Nat

/-- `st_mk_proj(sn, i, e)`: the handle of `proj sn i e` (`sn` a name handle, `i` any 64-bit value). -/
def mkProjC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK x.st x.img x.g ∧ DeclWordOK x.st x.img.ws ∧ (x.st.decodeN x.sn).isSome ∧
    (x.st.decodeE x.e).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.e
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.mkProj x.sn x.i x.e) x.img x.g [2] t s
  ends _ t a s := MakerEnds t a s
end MkProj

end ConLecheX86.Prove.Store
