import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftGoEC
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Walk.LiftGoCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo

open ConLecheX86.F2.Prove.Walk.LiftCode
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)

variable [XHost]

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st`, the image grew from `x.img`, the area keeps its length, the memo invariant at the NEW store, the stamps, the
other kinds' live slots. -/
structure LS.OK {V : Tables2} (x : LiftArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  memo : MemoOK (LiftP x.amount ls.st) liftKind x.gen ls.ws
  stamps : StampsLe x.gen ls.ws
  live : ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws x.gen ls.ws

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : LiftArgs V) : LS V := ⟨x.st, x.img, x.vi, x.ws⟩

/-- The visit's slot address without kind 3's offset (the text's `rcx` at `lift_go__miss`, which reads and writes
the slot at `+3145728`, `+3145736`, `+3145740`). -/
def slotAddr {V : Tables2} (x : LiftArgs V) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * ConLecheX86.Prove.Walk.slotOf (ConLecheX86.Prove.Walk.LiftGo.keyOf t))

/-- The registers at a cut below the frame (`n` bytes pushed): the stack pointer, the callee-saved registers the
walk keeps (`r13 r14 r15`), DF, `Kept`, the access facts, the stack bound of the entry. -/
def Frame {V : Tables2} (m dd : Nat) (x : LiftArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat ∧ 48 + m ≤ x.lim.toNat ∧
  t.regs.r13.toBitVec.toNat = x.amount ∧ x.amount < 2 ^ 32 ∧
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < satLbr ∧
  (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
  lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = false ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ WrOK x.wbase (8 * aWords) ∧
  x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StackOK dd t ∧ StoreImgOK2 x.st x.img ∧ dd < 2 ^ 64

/-- The words a compound arm pushed, below the return cell: key, slot address, the caller's rbx rbp r12. -/
def Pushed5 {V : Tables2} (x : LiftArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ ConLecheX86.Prove.Walk.LiftGo.keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The two words of `lift_go__miss` (before the arm's own pushes). -/
def Pushed2 {V : Tables2} (x : LiftArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ ConLecheX86.Prove.Walk.LiftGo.keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t)

/-- The store, the other tables and the walk words of a ghost state. -/
def LSCells {V : Tables2} (x : LiftArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws

/-- The memory at a cut of a compound arm: the return cell, the five pushed words, the rest of the grant, the
ghost state's cells, the caller's frame. -/
def Mem5 {V : Tables2} (dd : Nat) (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed5 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (LSCells x t ls ∗ R)

/-- The memory at `lift_go__notapp` (two words pushed, the entry's ghost state). -/
def Mem2 {V : Tables2} (dd : Nat) (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t (LS.ofArgs x) ∗ R)

inductive Cut (V : Tables2)
  | entry
  | bvar
  | miss
  | notapp
  | appF (f a : Nat) (ls : LS V)
  | appA (f a f' : Nat) (st1 : Store) (ls : LS V)
  | bin (ty b : Nat)
  | binT (ty b : Nat) (ls : LS V)
  | binE (ty b ty' : Nat) (ls : LS V)
  | binB (ty b ty' : Nat) (st1 : Store) (ls : LS V)
  | lett (ty v b : Nat)
  | letT (ty v b : Nat) (ls : LS V)
  | letV (ty v b ty' : Nat) (st1 : Store) (ls : LS V)
  | lettE (ty v b ty' v' : Nat) (st1 : Store) (ls : LS V)
  | letB (ty v b ty' v' : Nat) (st1 st2 : Store) (ls : LS V)
  | proj
  | out (r : Nat) (ls : LS V)

/-- The common register facts of a compound arm's cut (five words pushed): `rbx` = h, `rbp` = c. -/
def Arm {V : Tables2} (m dd : Nat) (x : LiftArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 40 s ∧ s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t ∧ s.regs.rbp.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.cOf t

def cuts (V : Tables2) (m dd : Nat) (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "lift_go" | .bvar => "lift_go__bvar" | .miss => "lift_go__miss" | .notapp => "lift_go__notapp"
    | .appF .. => "lift_go__app_f" | .appA .. => "lift_go__app_a"
    | .bin .. => "lift_go__bin" | .binT .. => "lift_go__bin_t" | .binE .. => "lift_go__bin_e" | .binB .. => "lift_go__bin_b"
    | .lett .. => "lift_go__let" | .letT .. => "lift_go__let_t" | .letV .. => "lift_go__let_v"
    | .lettE .. => "lift_go__let_e" | .letB .. => "lift_go__let_b" | .proj => "lift_go__proj" | .out .. => "lift_go__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (liftGoC V m dd).args x s ∧ (liftGoC V m dd).acc x s ∧
        StackOK dd s
    | .bvar => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (liftGoC V m dd).args x s ∧ (liftGoC V m dd).acc x s ∧
        StackOK dd s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ ∃ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.bvar i)
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (liftGoC V m dd).args x s ∧ (liftGoC V m dd).acc x s ∧
        StackOK dd s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rdx.toBitVec = ConLecheX86.Prove.Walk.LiftGo.keyOf t ∧ s.regs.rcx.toBitVec = slotAddr x t ∧
        s.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (ConLecheX86.Prove.Walk.LiftGo.hOf t) 0#32).setWidth 8 ∧
        (∀ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) ≠ some (.bvar i))
    | .notapp => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        s.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (ConLecheX86.Prove.Walk.LiftGo.hOf t) 0#32).setWidth 8 ∧
        x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        (∀ v, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some v → tagOf (.e v) ≠ 1 ∧ tagOf (.e v) ≠ 5)
    | .appF f a ls => fun s => Arm m dd x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.app f a) ∧
        lwE x.amount f (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .appA f a f' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.app f a) ∧
        lwE x.amount f (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (f', st1) ∧ s.regs.r12.toBitVec.toNat = f' ∧
        lwE x.amount a (ConLecheX86.Prove.Walk.LiftGo.cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE f').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .bin ty b => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        (x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.lam ty b) ∨ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.forallE ty b))
    | .binT ty b ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.lam ty b) ∨ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.forallE ty b)) ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .binE ty b ty' ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.lam ty b) ∨ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.forallE ty b)) ∧
        ConLecheX86.Prove.Walk.LiftGo.cOf t + 1 = satLbr ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (ty', ls.st) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .binB ty b ty' st1 ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.lam ty b) ∨ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.forallE ty b)) ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        lwE x.amount b (ConLecheX86.Prove.Walk.LiftGo.cOf t + 1) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .lett ty v b => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b)
    | .letT ty v b ls => fun s => Arm m dd x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b) ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .letV ty v b ty' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b) ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        lwE x.amount v (ConLecheX86.Prove.Walk.LiftGo.cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .lettE ty v b ty' v' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b) ∧
        ConLecheX86.Prove.Walk.LiftGo.cOf t + 1 = satLbr ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (ty', st1) ∧ lwE x.amount v (ConLecheX86.Prove.Walk.LiftGo.cOf t) st1 = some (v', ls.st) ∧
        s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ (ls.st.decodeE v').isSome ∧
        ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
    | .letB ty v b ty' v' st1 st2 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b) ∧
        lwE x.amount ty (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (ty', st1) ∧ lwE x.amount v (ConLecheX86.Prove.Walk.LiftGo.cOf t) st1 = some (v', st2) ∧
        s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 ∧
        lwE x.amount b (ConLecheX86.Prove.Walk.LiftGo.cOf t + 1) st2 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ Ext st2 ls.st ∧ (ls.st.decodeE ty').isSome ∧ (ls.st.decodeE v').isSome ∧
        ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
    | .proj => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        ∃ sn i e, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.proj sn i e)
    | .out r ls => fun s => Frame m dd x t 40 s ∧
        lw x.amount (ConLecheX86.Prove.Walk.LiftGo.hOf t) (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st = some (r, ls.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
  mem
    | .entry | .bvar | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((liftGoC V m dd).pre x t.noMem ∗ R))
    | .notapp | .bin .. | .lett .. | .proj => fun _ => SepProp.Satisfies (Mem2 dd x R ra t)
    | .appF _ _ ls | .appA _ _ _ _ ls | .binT _ _ ls | .binE _ _ _ ls | .binB _ _ _ _ ls | .letT _ _ _ ls | .letV _ _ _ _ _ ls
    | .lettE _ _ _ _ _ _ ls | .letB _ _ _ _ _ _ _ ls | .out _ ls => fun _ => SepProp.Satisfies (Mem5 dd x R ra t ls)
  meas
    | .entry => fun _ => 22 | .bvar => fun _ => 21 | .miss => fun _ => 21 | .notapp => fun _ => 19 | .bin .. => fun _ => 18 | .lett .. => fun _ => 18
    | .proj => fun _ => 18
    | .appF .. => fun _ => 10 | .appA .. => fun _ => 9
    | .binT .. => fun _ => 11 | .binE .. => fun _ => 10 | .binB .. => fun _ => 9
    | .letT .. => fun _ => 12 | .letV .. => fun _ => 11 | .lettE .. => fun _ => 10 | .letB .. => fun _ => 9
    | .out .. => fun _ => 1

/-- **What the regions assume**: the other tables' keep lemmas and declaration words, the walk itself at the
reservation `dd - 48` (the induction hypothesis), the question at the depth `satLbr` there, the makers at the reservation `mk`. -/
structure Callees (V : Tables2) (mk dd : Nat) : Prop where
  keep : TablesKeep2 V
  decl : VDecl V
  go : 48 ≤ dd → (liftGoC V mk (dd - 48)).Meets (dd - 48) (Kraken.Labels.label! "lift_go")
  edge : 48 ≤ dd → (liftGoEC (dd - 48)).Meets (dd - 48) (Kraken.Labels.label! "lift_go_e")
  app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app")
  lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam")
  pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi")
  bvar : (mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar")
  lett : (mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem liftGoC_pre (V : Tables2) (mk dd : Nat) (x : LiftArgs V) (t : MachineData) :
    (liftGoC V mk dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws) := rfl

end ConLecheX86.F2.Prove.Walk.LiftGo
