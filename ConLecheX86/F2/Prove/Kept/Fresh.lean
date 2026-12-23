import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.Fresh

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh
open_if_ns ConLecheX86.Prove.Kept.Fresh
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

/-- **The image after the refresh**: the arena words only (`FreshW`: unchanged, or a live header with bit 10
cleared); top, limit and the hot tables equal. -/
def FreshWords (st : Store) (img img' : StoreImg2) : Prop :=
  img' = { img with us := img'.us } ∧ FreshW st img.us img'.us

/-- The ghost of a call of `kr_fresh`: the store and its image, the view, the words `S_OVL_N`, `S_LIT_RES`,
`S_STACK_LIMIT`, the stack area's lowest byte and the node. -/
structure FArgs where
  st : Store
  img : StoreImg2
  V : EnvV
  ovl : BitVec 64
  lit : BitVec 64
  lim : BitVec 64
  lo : BitVec 64
  h : Handle

/-- The memory of a call: the store's cells, the three state words, the stack area `[lo, r - 16)`. -/
def fCells (B S : BitVec 64) (x : FArgs) (img : StoreImg2) (r : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ ((S + 536#64) ↦₆₄ x.ovl) ∗ ((S + 704#64) ↦₆₄ x.lit) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo ((r - 16#64).toNat - x.lo.toNat)

variable [XHost]

/-- **The contract of `kr_fresh`** (reservation 16). -/
def freshC : Contract FArgs where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.img t.regs.rsp.toBitVec
  args x t := StoreImgOK2 x.st x.img ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ (x.st.decodeE x.h).isSome ∧
    (x.ovl = 0#64 ↔ x.V.ovl = []) ∧ x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧
    (x.V.ovl = [] → NameOK x.st x.V x.img.us) ∧ x.lo.toNat + 16 ≤ x.lim.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2,
    ⌜ConLecheX86.Prove.Kept.Fresh.freshStore x.st x.V x.h = some st' ∧ StoreImgOK2 st' img' ∧ FreshWords x.st x.img img' ∧
      s.regs.rax.toBitVec.toNat = (if st'.res.contains x.h then 0 else 1)⌝ ∗
    fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x img' t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧
    StackArea x.lo (t.regs.rsp.toBitVec - 16#64)

end ConLecheX86.F2.Prove.Kept.Fresh
