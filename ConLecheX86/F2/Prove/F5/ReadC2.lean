import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.M3k.LBV
import ConLecheX86.Prove.F5.ReadC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.Read

/-- The ghost of a call of a read-only walk: the store, its image, the stack-limit word, the stack area's
lowest byte. -/
structure RdArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  lo : BitVec 64

/-- The cells a reader is handed: the arena units, the stack-limit word, the stack area below the entry. -/
def RdCells (x : RdArgs) (t : MachineData) : SepProp :=
  X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

variable [XHost]

/-- **The reader form**: `model st t` is the model's answer on the argument registers of `t`, `need st t` what
the reader asks of them. -/
def readC (need : Store → MachineData → Prop) (model : Store → MachineData → Option Bool) : Contract RdArgs where
  pre x t := RdCells x t
  args x t := StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧ need x.st t
  post x t _ := RdCells x t
  res x t s := ∃ b : Bool, model x.st t = some b ∧ s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    StackArea x.lo t.regs.rsp.toBitVec

export ConLecheX86.Prove.F5.Read (sLbvBase lbvSlots lbvWords LbvImg LbvImg.mk LbvImg.base LbvImg.ws
  LbvImg.claim LbvImg.OK LbvImg.cells LbvImg.acc)

/-- The ghost values of a reader that is lent LBV as well. -/
structure LbvArgs extends RdArgs where
  li : LbvImg

/-- The cells such a reader is handed: `RdCells` and LBV's, the table at the state block. -/
def LbvCells (x : LbvArgs) (t : MachineData) : SepProp :=
  RdCells x.toRdArgs t ∗ x.li.cells t.regs.r14.toBitVec

/-- **The reader form that is lent LBV**: `readC` with the memo's table in the cells, the access facts, the
arguments and the post. The store is not touched, so the answer is the same model read as `readC`'s; what the
post gives back is the table's words, of the same length and sound for the same store. -/
def lbvReadC (need : Store → MachineData → Prop) (model : Store → MachineData → Option Bool) :
    Contract LbvArgs where
  pre x t := LbvCells x t
  args x t := StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    x.li.ws.length = lbvWords ∧ x.li.base.toNat + 8 * lbvWords ≤ 2 ^ 64 ∧ x.li.OK x.st ∧ need x.st t
  post x t _ := ∃∗ ws' : List (BitVec 64),
    ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws'⟩ x.st⌝ ∗
      (RdCells x.toRdArgs t ∗ LbvImg.cells ⟨x.li.base, ws'⟩ t.regs.r14.toBitVec)
  res x t s := ∃ b : Bool, model x.st t = some b ∧ s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.li.acc t.regs.r14.toBitVec

export ConLecheX86.Prove.F5.Read (LAny cells_any post_eq)

/-- **`has_loose_bvar_in(rdi d, rsi w, rdx e)`**: `hasLooseBVarInH d w e`'s value; `e` a live expression handle.
Lent LBV: the walk takes the memo arm when byte 1 of the root node is at least 240. -/
def hasLooseBVarInC : Contract LbvArgs :=
  lbvReadC (fun st t => (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => if t.regs.rsi.toBitVec.toNat = 0 then some false
      else looseBVarInS st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat)

/-- **`has_loose_bvar(rdi i, rsi e)`**: `hasLooseBVarBH i e`'s value; `e` a live expression handle. Lent LBV as
`hasLooseBVarInC` is. -/
def hasLooseBVarC : Contract LbvArgs :=
  lbvReadC (fun st t => (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => looseBVarBS st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat)

end ConLecheX86.F2.Prove.F5.Read
