import ConLecheX86.F2.Prove.Walk.LnC
import ConLecheX86.F2.Prove.Walk.CallHeW
import ConLecheX86.F2.Prove.Walk.LnLeft
import ConLecheX86.F2.Prove.Walk.LnCode
import ConLecheX86.F2.Prove.Walk.LiftGoCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln
open_if_ns ConLecheX86.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo

open ConLecheX86.F2.Prove.Walk.LnCode
open_if_ns ConLecheX86.F2.Prove.Walk

structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  nst : Wn.NumSt

variable [XHost]

structure LS.OK {V : Tables2} (x : LnArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  memo : LnMemo x.amount ls.st x.nst ls.nst

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : LnArgs V) : LS V := ⟨x.st, x.img, x.vi, x.nst⟩

def keyOf {V : Tables2} (x : LnArgs V) (t : MachineData) : BitVec 64 := Wn.keyP (ConLecheX86.Prove.Walk.LiftGo.hOf t) (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.nst.num

def slotAddr {V : Tables2} (x : LnArgs V) (_t : MachineData) : BitVec 64 := x.pl.off

/-- The registers at a cut below the frame (`n` bytes pushed): the stack pointer, the callee-saved registers the
walk keeps (`r13 r14 r15`), DF, `Kept`, the access facts, the stack bound of the entry. -/
def Frame {V : Tables2} (m dd : Nat) (x : LnArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat ∧ 48 + m ≤ x.lim.toNat ∧
  t.regs.r13.toBitVec.toNat = x.amount ∧ x.amount < 2 ^ 32 ∧
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < satLbr ∧
  (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
  lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = false ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ Wn.NumAcc t.regs.r14.toBitVec ∧
  Wn.IsPlace x.pl ∧ StackOK dd t ∧ StoreImgOK2 x.st x.img ∧ dd < 2 ^ 64

/-- The words a compound arm pushed, below the return cell: key, slot address, the caller's rbx rbp r12. -/
def Pushed5 {V : Tables2} (x : LnArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec)

def Pushed2 {V : Tables2} (x : LnArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t)

/-- The store, the other tables and the walk words of a ghost state. -/
def LSCells {V : Tables2} (x : LnArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗
    LnCells t.regs.r14.toBitVec x.lim ls.nst

def LnWay {V : Tables2} (dd : Nat) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (s : MachineState) : Prop :=
  s.pc = Kraken.Labels.label! "wk_own_full" ∧ s.data.regs.r14 = t.regs.r14 ∧ s.data.regs.r15 = t.regs.r15 ∧ s.data.df = false ∧
    ∃ ls : LS V, LS.OK x t.regs.r14.toBitVec ls ∧ LnLeft x.amount (ConLecheX86.Prove.Walk.LiftGo.hOf t) (ConLecheX86.Prove.Walk.LiftGo.cOf t) x.st ls.st ∧
      (s.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t ls ∗ R)))

abbrev LnPost (V : Tables2) (mk dd : Nat) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  Whole.OutcomeW (lnGoC V mk dd) (LnWay dd) dd x R ra t

def LnEWay (dd : Nat) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) (s : MachineState) : Prop :=
  s.pc = Kraken.Labels.label! "wk_own_full" ∧ s.data.regs.r14 = t.regs.r14 ∧ s.data.regs.r15 = t.regs.r15 ∧ s.data.df = false ∧
    ∃ nst' : Wn.NumSt, LnMemo x.amount x.st x.nst nst' ∧
      (s.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ LnCells t.regs.r14.toBitVec x.lim nst') ∗ R)))

abbrev LnEPost (dd : Nat) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  Whole.OutcomeW (lnGoEC dd) (LnEWay dd) dd x R ra t

/-- The memory at a cut of a compound arm: the return cell, the five pushed words, the rest of the grant, the
ghost state's cells, the caller's frame. -/
def Mem5 {V : Tables2} (dd : Nat) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed5 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (LSCells x t ls ∗ R)

def Mem2 {V : Tables2} (dd : Nat) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t (LS.ofArgs x) ∗ R)

inductive Cut (V : Tables2)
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
def Arm {V : Tables2} (m dd : Nat) (x : LnArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 40 s ∧ s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t ∧ s.regs.rbp.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.cOf t

def cuts (V : Tables2) (m dd : Nat) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .bvar => "lift_gn__bvar" | .miss => "lift_gn__miss" | .notapp => "lift_gn__notapp"
    | .appF .. => "lift_gn__app_f" | .appA .. => "lift_gn__app_a"
    | .bin .. => "lift_gn__bin" | .binT .. => "lift_gn__bin_t" | .binE .. => "lift_gn__bin_e" | .binB .. => "lift_gn__bin_b"
    | .lett .. => "lift_gn__let" | .letT .. => "lift_gn__let_t" | .letV .. => "lift_gn__let_v"
    | .lettE .. => "lift_gn__let_e" | .letB .. => "lift_gn__let_b" | .proj => "lift_gn__proj" | .out .. => "lift_gn__out"
  pre
    | .bvar => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lnGoC V m dd).args x s ∧ (lnGoC V m dd).acc x s ∧
        StackOK dd s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ ∃ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.bvar i)
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lnGoC V m dd).args x s ∧ (lnGoC V m dd).acc x s ∧
        StackOK dd s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rdx.toBitVec = keyOf x t ∧ s.regs.rcx.toBitVec = slotAddr x t ∧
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
    | .bvar | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((lnGoC V m dd).pre x t.noMem ∗ R))
    | .notapp | .bin .. | .lett .. | .proj => fun _ => SepProp.Satisfies (Mem2 dd x R ra t)
    | .appF _ _ ls | .appA _ _ _ _ ls | .binT _ _ ls | .binE _ _ _ ls | .binB _ _ _ _ ls | .letT _ _ _ ls | .letV _ _ _ _ _ ls
    | .lettE _ _ _ _ _ _ ls | .letB _ _ _ _ _ _ _ ls | .out _ ls => fun _ => SepProp.Satisfies (Mem5 dd x R ra t ls)
  meas
    | .bvar => fun _ => 21 | .miss => fun _ => 21 | .notapp => fun _ => 19 | .bin .. => fun _ => 18 | .lett .. => fun _ => 18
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
  go : 48 ≤ dd → Whole.MeetsW (lnGoC V mk (dd - 48)) (LnWay (dd - 48)) (dd - 48) (Kraken.Labels.label! "lift_gn")
  edge : 48 ≤ dd → Whole.MeetsW (lnGoEC (dd - 48)) (LnEWay (dd - 48)) (dd - 48) (Kraken.Labels.label! "lift_gn_e")
  app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app")
  lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam")
  pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi")
  bvar : (mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar")
  lett : (mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")
  room : 32 ≤ mk

inductive FCut
  | entry
  | over

def fcuts (V : Tables2) (m dd : Nat) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "lift_gn" | .over => "lift_gn__over"
  pre
    | .entry => fun s => s = t ∧ t.df = false ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lnGoC V m dd).args x t ∧ (lnGoC V m dd).acc x t ∧ StackOK dd t
    | .over => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lnGoC V m dd).args x t ∧ (lnGoC V m dd).acc x t ∧
        StackOK dd t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rdx.toBitVec = keyOf x t ∧ (∃ i, Wn.IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧
        (∀ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) ≠ some (.bvar i))
  mem _ := fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((lnGoC V m dd).pre x t.noMem ∗ R))
  meas | .entry => fun _ => 2 | .over => fun _ => 1

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem lnGoC_pre (V : Tables2) (mk dd : Nat) (x : LnArgs V) (t : MachineData) :
    (lnGoC V mk dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ LnCells t.regs.r14.toBitVec x.lim x.nst) := rfl

end ConLecheX86.F2.Prove.Walk.Ln
