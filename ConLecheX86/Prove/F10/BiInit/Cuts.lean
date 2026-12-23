import ConLecheX86.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.F10.BiInit.Code
import X86WP.Loop.Tactic
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.F10.BiInit

/-- The 20 arms of the dispatch. -/
inductive Arm
  | copy | lit | app | pi | lam | const | bvar | nstr | str | llist | sort | lparam | lsucc | lmax | fvar | nanon
  | lzero | flag | proj | natlit
  deriving DecidableEq

/-- The label of an arm. -/
def Arm.lab : Arm → String
  | .copy => "bi_init__copy" | .lit => "bi_init__lit" | .app => "bi_init__app" | .pi => "bi_init__pi"
  | .lam => "bi_init__lam" | .const => "bi_init__const" | .bvar => "bi_init__bvar" | .nstr => "bi_init__nstr"
  | .str => "bi_init__str" | .llist => "bi_init__llist" | .sort => "bi_init__sort" | .lparam => "bi_init__lparam"
  | .lsucc => "bi_init__lsucc" | .lmax => "bi_init__lmax" | .fvar => "bi_init__fvar" | .nanon => "bi_init__nanon"
  | .lzero => "bi_init__lzero" | .flag => "bi_init__flag" | .proj => "bi_init__proj0" | .natlit => "bi_init__natlit"

/-- The op of an arm. -/
def Arm.op : Arm → Nat
  | .str => 1 | .nanon => 2 | .nstr => 3 | .lzero => 4 | .lsucc => 5 | .lmax => 6 | .lparam => 7 | .llist => 8
  | .sort => 9 | .const => 10 | .bvar => 11 | .fvar => 12 | .app => 13 | .lam => 14 | .pi => 15 | .copy => 16
  | .lit => 17 | .flag => 18 | .proj => 19 | .natlit => 20

/-- The ghost values at a cut of the loop. -/
structure LoopG (T : BiTabs) where
  img : StoreImg
  vi : T.V.Img
  hs : List (BitVec 32)
  r : BiSt
  g : BG

variable [XHost]

/-- The registers at the loop head after `k` steps (entry state `t`). -/
def LoopRegs {T : BiTabs} (x : Args T) (t : MachineData) (k : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rbx.toBitVec = stepsA ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 x.ws.length ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 k

/-- The registers at an arm: the loop head's, and the decoded fields of word `k`, whose op is the arm's. -/
def ArmRegs {T : BiTabs} (x : Args T) (t : MachineData) (o : Arm) (k : Nat) (s : MachineData) : Prop :=
  LoopRegs x t k s ∧ k < x.ws.length ∧ (decStep (x.mws.getD k 0)).op = o.op ∧
    (decStep (x.mws.getD k 0)).dst < cBIH ∧
    rg s.regs.rbp = (decStep (x.mws.getD k 0)).dst ∧ rg s.regs.rdi = (decStep (x.mws.getD k 0)).a ∧
    rg s.regs.rsi = (decStep (x.mws.getD k 0)).b

/-- The stack at a cut of the loop, relative to the cut's `rsp` (40 below the entry's): the call cell and the pad
(regions), the four saved words, the return cell. -/
def StackCells (t : MachineData) (ra : Int64) (r : BitVec 64) : SepProp :=
  memRegion (r - 8#64) 8 ∗ memRegion r 8 ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec)

/-- The memory at a cut of the loop (state `s`). -/
def LoopMem {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64) (t : MachineData) (c : LoopG T)
    (s : MachineData) : SepProp :=
  StackCells t ra s.regs.rsp.toBitVec ∗
    (BiCells T s.regs.r15.toBitVec s.regs.r14.toBitVec c.img c.vi c.hs x.bt x.bf x.ws x.bs ∗ R)

/-- The cuts of `bi_init`. -/
inductive Cut (T : BiTabs)
  | entry
  | loop (k : Nat) (c : LoopG T)
  | arm (o : Arm) (k : Nat) (c : LoopG T)

end ConLecheX86.Prove.F10.BiInit
