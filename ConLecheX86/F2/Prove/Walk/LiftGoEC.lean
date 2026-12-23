import ConLecheX86.F2.Prove.Walk.LiftGoC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- The ghost values of a call of `lift_go_e`. -/
structure LiftEArgs where
  st : Store
  img : StoreImg2
  amount : Nat
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

variable [XHost]

/-- **The contract of `lift_go_e`** at the reservation `dd`: the answer is the term itself, which is the walk's answer at the
depth `satLbr`; or the give-up. -/
def liftGoEC (dd : Nat) : Contract LiftEArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws
  args x t := StoreImgOK2 x.st x.img ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (LiftP x.amount x.st) liftKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    32 ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 ≤ dd + x.lim.toNat)
  post x t s := ∃∗ ws' : List (BitVec 64),
    ⌜s.regs.rax.toBitVec = t.regs.rdi.toBitVec ∧
      Stable x.amount x.st t.regs.rdi.toBitVec.toNat satLbr t.regs.rdi.toBitVec.toNat ∧
      ws'.length = aWords ∧ MemoOK (LiftP x.amount x.st) liftKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.Walk
