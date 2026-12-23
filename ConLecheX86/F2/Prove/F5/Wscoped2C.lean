import ConLecheX86.Prove.F5.Wscoped
import ConLecheX86.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86.Hand.WscTab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

/-- The number of words of the table WSC. -/
def wscWords : Nat := 2097152

/-- The cells of the table WSC: `2^21` words at `S + 37748736`. -/
def WscCells (S : BitVec 64) (wsc : List (BitVec 64)) : SepProp := (S + 37748736#64) ↦₆₄* wsc

/-! ## The contracts -/

/-- The ghost values of a call of `wscoped` or `wscoped_go`. -/
structure WsArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  lo : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  ws : List (BitVec 64)
  wsc : List (BitVec 64)

/-- The cells: the arena words, the walk words at the generation `gen` and the area `ws`, the stack area. -/
def WsCells (x : WsArgs) (gen : BitVec 32) (ws : List (BitVec 64)) (t : MachineData) : SepProp :=
  (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ LiftCells t.regs.r14.toBitVec x.lim gen x.wbase ws ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

variable [XHost]

/-- The access facts: the arena readable, the limit word and `S_WALK_BASE` readable, `S_WALK_GEN` writable, the
T14 area writable, the stack area, the table WSC writable. -/
def WsAcc (x : WsArgs) (t : MachineData) : Prop :=
  RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧
    WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    WrOK (t.regs.r14.toBitVec + 37748736#64) (8 * wscWords)

/-- **The contract of `wscoped_go(rdi e, rsi c)`**. -/
def wscopedGoC : Contract WsArgs where
  pre x t := WsCells x x.gen x.ws t ∗ WscCells t.regs.r14.toBitVec x.wsc
  args x t := StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧ x.st.hasFV t.regs.rdi.toBitVec.toNat = true ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    x.wsc.length = wscWords ∧ ConLecheX86.Hand.WscTab.WscOK x.st x.wsc
  post x t _ := ∃∗ wsc' : List (BitVec 64),
    ⌜wsc'.length = wscWords ∧ ConLecheX86.Hand.WscTab.WscOK x.st wsc'⌝ ∗
      (WsCells x x.gen x.ws t ∗ WscCells t.regs.r14.toBitVec wsc')
  res x t s := ∃ b : Bool, wscopedBW x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = some b ∧
    s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := WsAcc x t

/-- **The contract of `wscoped(rdi d, rsi e)`**. -/
def wscoped2C : Contract WsArgs where
  pre x t := WsCells x x.gen x.ws t ∗ WscCells t.regs.r14.toBitVec x.wsc
  args x t := StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    x.wsc.length = wscWords ∧ ConLecheX86.Hand.WscTab.WscOK x.st x.wsc
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ wsc' : List (BitVec 64),
    ⌜ws'.length = aWords ∧ StampsLe gen' ws' ∧ wsc'.length = wscWords ∧
      ConLecheX86.Hand.WscTab.WscOK x.st wsc'⌝ ∗ (WsCells x gen' ws' t ∗ WscCells t.regs.r14.toBitVec wsc')
  res x t s := ∃ b : Bool, wscopedBW x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some b ∧
    s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := WsAcc x t

end ConLecheX86.F2.Prove.F5.Wscoped2
