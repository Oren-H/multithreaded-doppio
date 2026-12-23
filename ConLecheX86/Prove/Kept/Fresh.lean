import ConLecheX86.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.Fresh

def kfB0 : Program := ⸨prog|
kr_fresh:
    cmpq $0, 536(%r14)
    jne kr_fresh__phase
    subq $8, %rsp
    callq res_walk
    addq $8, %rsp
    xorl $1, %eax
    retq⸩

def freshStore (st : Store) (V : EnvV) (h : Handle) : Option Store :=
  if V.ovl.isEmpty then (resMarkH st V st.natRes st.strRes h).map (·.2) else some st

/-- **The image after the refresh**: the arena words only (`FreshW`: unchanged, or a live header with bit 10
cleared); top, limit and the hot tables equal. -/
def FreshWords (st : Store) (img img' : StoreImg) : Prop :=
  img' = { img with ws := img'.ws } ∧ FreshW st img.ws img'.ws

/-- The ghost of a call of `kr_fresh`: the store and its image, the view, the words `S_OVL_N`, `S_LIT_RES`,
`S_STACK_LIMIT`, the stack area's lowest byte and the node. -/
structure FArgs where
  st : Store
  img : StoreImg
  V : EnvV
  ovl : BitVec 64
  lit : BitVec 64
  lim : BitVec 64
  lo : BitVec 64
  h : Handle

/-- The memory of a call: the store's cells, the three state words, the stack area `[lo, r - 16)`. -/
def fCells (B S : BitVec 64) (x : FArgs) (img : StoreImg) (r : BitVec 64) : SepProp :=
  StoreCells B S img ∗ ((S + 536#64) ↦₆₄ x.ovl) ∗ ((S + 704#64) ↦₆₄ x.lit) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo ((r - 16#64).toNat - x.lo.toNat)

variable [XHost]

/-- **The contract of `kr_fresh`** (reservation 16). -/
def freshC : Contract FArgs where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.img t.regs.rsp.toBitVec
  args x t := StoreImgOK x.st x.img ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ (x.st.decodeE x.h).isSome ∧
    (x.ovl = 0#64 ↔ x.V.ovl = []) ∧ x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧
    (x.V.ovl = [] → NameOK x.st x.V x.img.ws) ∧ x.lo.toNat + 16 ≤ x.lim.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg,
    ⌜freshStore x.st x.V x.h = some st' ∧ StoreImgOK st' img' ∧ FreshWords x.st x.img img' ∧
      s.regs.rax.toBitVec.toNat = (if st'.res.contains x.h then 0 else 1)⌝ ∗
    fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x img' t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧
    StackArea x.lo (t.regs.rsp.toBitVec - 16#64)

end ConLecheX86.Prove.Kept.Fresh
