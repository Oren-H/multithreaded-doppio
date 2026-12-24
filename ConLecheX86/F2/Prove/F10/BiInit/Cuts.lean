import ConLecheX86.Prove.F10.BiInit.Cuts
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.BiInit.Code
import X86WP.Loop.Tactic
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F10.BiInit (Arm Arm.op StackCells rg stepsA nstepsA strlenA strsA HRel)

namespace ConLecheX86.F2.Prove.F10.BiInit

/-- The ghost values at a cut of the loop. -/
structure LoopG (T : BiTabs) where
  img : StoreImg2
  vi : T.V.Img
  hs : List (BitVec 32)
  r : BiSt
  g : BG

/-- **The loop invariant** after `k` steps. -/
structure Inv {T : BiTabs} (x : Args T) (k : Nat) (c : LoopG T) : Prop where
  le : k ≤ x.ws.length
  run : runStepsF2 x.bs (x.mws.take k) x.r0 = some c.r
  ghost : runG x.bs (x.mws.take k) x.g0 = some c.g
  gall : (runG x.bs x.mws x.g0).isSome
  img : StoreImgOK2 c.r.st c.img
  vok : T.V.ok c.r.st c.img c.vi
  grow : Geom x.img c.img
  rel : Rel c.r.st c.r.H c.g.H
  frel : FRel c.r.st c.r.flags c.g.flags
  hrel : HRel c.r.H c.hs
  w2 : NameW2 c.r.st c.img.us (flagT c.r.flags)
  e2 : ElW2 c.r.st c.img.us
  c3 : ConstW3 c.r.st c.img.us
  decl : ∀ h, c.r.st.declOf h = 0
  fl : ∀ p ∈ c.r.flags, p.2 < 256
  wsl : x.ws.length < 2 ^ 60
  bsl : x.bs.length < 2 ^ 60
  pads : ConLecheX86.Model.Store.FrontPads2 c.r.st c.img.us
  /-- nothing is open -/
  ctx : c.r.st.ctx = []
  /-- nothing stands below the arena's floor: the builtins are written before any fold -/
  flo : c.img.fl = 0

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

/-- The access facts at a cut: the call's, at the entry state's `r14`/`r15`, and the stack. -/
def CutAcc {T : BiTabs} (x : Args T) (t : MachineData) (c : LoopG T) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec c.img ∧ T.V.acc t.regs.r14.toBitVec c.vi ∧
    WrOK (t.regs.r14.toBitVec + 8192#64) 16384 ∧ RdOK stepsA (8 * x.ws.length) ∧ RdOK nstepsA 8 ∧
    RdOK strlenA 8 ∧ RdOK strsA x.bs.length ∧ StackOK 48 t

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

/-- **The table of cuts** of a call `t` with ghost `x`, frame `R`, return address `ra`. -/
def cuts {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "bi_init"
    | .loop _ _ => "bi_init__loop"
    | .arm .copy _ _ => "bi_init__copy"
    | .arm .lit _ _ => "bi_init__lit"
    | .arm .app _ _ => "bi_init__app"
    | .arm .pi _ _ => "bi_init__pi"
    | .arm .lam _ _ => "bi_init__lam"
    | .arm .const _ _ => "bi_init__const"
    | .arm .bvar _ _ => "bi_init__bvar"
    | .arm .nstr _ _ => "bi_init__nstr"
    | .arm .str _ _ => "bi_init__str"
    | .arm .llist _ _ => "bi_init__llist"
    | .arm .sort _ _ => "bi_init__sort"
    | .arm .lparam _ _ => "bi_init__lparam"
    | .arm .lsucc _ _ => "bi_init__lsucc"
    | .arm .lmax _ _ => "bi_init__lmax"
    | .arm .fvar _ _ => "bi_init__fvar"
    | .arm .nanon _ _ => "bi_init__nanon"
    | .arm .lzero _ _ => "bi_init__lzero"
    | .arm .flag _ _ => "bi_init__flag"
    | .arm .proj _ _ => "bi_init__proj0"
    | .arm .natlit _ _ => "bi_init__natlit"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ ArgsOK x ∧ ArgsAcc x s ∧ StackOK 48 s
    | .loop k c => fun s => LoopRegs x t k s ∧ Inv x k c ∧ CutAcc x t c ∧ t.regs.rsp.toBitVec.toNat % 16 = 8
    | .arm o k c => fun s => ArmRegs x t o k s ∧ Inv x k c ∧ CutAcc x t c ∧ t.regs.rsp.toBitVec.toNat % 16 = 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ ((biInitC T).pre x t.noMem ∗ R))
    | .loop _ c => fun s => SepProp.Satisfies (LoopMem x R ra t c s)
    | .arm _ _ c => fun s => SepProp.Satisfies (LoopMem x R ra t c s)
  meas
    | .entry => fun _ => 2 * x.ws.length + 2
    | .loop k _ => fun _ => 2 * (x.ws.length - k) + 1
    | .arm _ k _ => fun _ => 2 * (x.ws.length - k)

/-- The target of every region: the contract's outcome. -/
abbrev Post {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  (biInitC T).Outcome 48 x R ra t

end ConLecheX86.F2.Prove.F10.BiInit
