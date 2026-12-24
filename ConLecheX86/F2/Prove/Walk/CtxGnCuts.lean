import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.ClBack
import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.F2.Prove.Walk.CtxGnCode
import ConLecheX86.F2.Prove.Walk.ClNone
import ConLecheX86.F2.Prove.Ctx.PlaceC
import ConLecheX86.Prove.Walk.AbsGoC
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode

structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)
  pw : PW
  gen : BitVec 32
  c48 : BitVec 64

variable [XHost]

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st`, the image grew from `x.img`, the area keeps its length, the memo invariant at the NEW store, the stamps, the
other kinds' live slots. -/
structure LS.OK {V : Tables2} (x : GnArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  memo : GnMemo ls.st x.d x.vs x.opened ls.pw ls.gen ls.ws
  stamps : StampsLe ls.gen ls.ws
  live : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws ls.gen ls.ws
  ptop : ls.pw.fixN = x.pw.fixN
  plc : PwOK ls.st x.opened ls.pw

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : GnArgs V) : LS V := ⟨x.st, x.img, x.vi, x.ws, x.pw, x.gen, x.c48⟩

def keyOf {V : Tables2} (x : GnArgs V) (t : MachineData) : BitVec 64 := Wn.keyP t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.pw.nst.num

def PlOK (pl : BitVec 64) : Prop := ∃ i, Wn.IsPlace i ∧ pl = i.off

/-- The registers at a cut below the frame (`n` bytes pushed): the stack pointer, the callee-saved registers the
walk keeps (`r13 r14 r15`), DF, `Kept`, the access facts, the stack bound of the entry. -/
def Frame {V : Tables2} (m dd : Nat) (x : GnArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat ∧ (48 + m ≤ x.lim.toNat ∧ 32 ≤ m ∧ 32 ≤ dd) ∧
  t.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ (x.vs.length < 2 ^ 32 ∧ Nest x.toCtxArgs t.regs.r14.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) ∧
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < 65534 ∧
  (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
  fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ (WrOK x.wbase (8 * aWords) ∧ WrOK (t.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords)) ∧
  x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StackOK dd t ∧ StoreImgOK2 x.st x.img ∧ dd < 2 ^ 64

/-- The words a compound arm pushed, below the return cell: key, slot address, the caller's rbx rbp r12. -/
def Pushed5 {V : Tables2} (x : GnArgs V) (pl : BitVec 64) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ pl) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec)

def Pushed2 {V : Tables2} (x : GnArgs V) (pl : BitVec 64) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ pl)

/-- The store, the other tables and the walk words of a ghost state. -/
def LSCells {V : Tables2} (x : GnArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗
    CxCells t.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws x.low x.cw ls.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ ls.c48)

/-- The memory at a cut of a compound arm: the return cell, the five pushed words, the rest of the grant, the
ghost state's cells, the caller's frame. -/
def Mem5 {V : Tables2} (dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed5 x pl t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (LSCells x t ls ∗ R)

def Mem2 {V : Tables2} (dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x pl t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t (LS.ofArgs x) ∗ R)

/-- The words the application arm pushed, below the return cell: key, slot address, the caller's r12. -/
def Pushed3 {V : Tables2} (x : GnArgs V) (pl : BitVec 64) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ pl) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The memory at a cut of the application arm: the return cell, the three pushed words, the rest of the grant,
the ghost state's cells, the caller's frame. -/
def Mem3 {V : Tables2} (dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x pl t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗ (LSCells x t ls ∗ R)

def Mem2L {V : Tables2} (dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x pl t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t ls ∗ R)

/-- The visited handle and cursor. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev cOf (t : MachineData) : Nat := t.regs.rsi.toBitVec.toNat

def gnBackAt : Int64 := Kraken.Labels.label! "ctx_back"

def BackMem {V : Tables2} (dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t ls ∗ R)

structure GnBack {V : Tables2} (dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop where
  pc : st.pc = gnBackAt
  r13 : st.data.regs.r13 = t.regs.r13
  r14 : st.data.regs.r14 = t.regs.r14
  r15 : st.data.regs.r15 = t.regs.r15
  df : st.data.df = false
  kept : Kept t st.data
  mem : ∃ ls : LS V, LS.OK x t.regs.r14.toBitVec ls ∧ ClBack x.d x.vs (hOf t) (cOf t) x.st ls.st ∧ (st.data.dmem ⊨ BackMem dd x R ra t ls)

abbrev GnOut (V : Tables2) (m dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Whole.OutcomeW (ctxGnC V m dd) (GnBack dd) dd x R ra t st

inductive Cut (V : Tables2)
  | miss
  | notapp
  | appF (f a : Nat) (ls : LS V)
  | appA (f a f' : Nat) (st1 : Store) (ls : LS V)
  | bin (ty b : Nat)
  | binT (ty b : Nat) (ls : LS V)
  | binB (ty b ty' : Nat) (st1 : Store) (ls : LS V)
  | binE (ty b : Nat) (ls : LS V)
  | lett (ty v b : Nat)
  | letT (ty v b : Nat) (ls : LS V)
  | letV (ty v b ty' : Nat) (st1 : Store) (ls : LS V)
  | letB (ty v b ty' v' : Nat) (st1 st2 : Store) (ls : LS V)
  | letE (ty v b ty' v' : Nat) (st1 : Store) (ls : LS V)
  | proj
  | out (r : Nat) (ls : LS V)
  | outA (r : Nat) (ls : LS V)
  | out2 (r : Nat) (ls : LS V)

/-- The common register facts of a compound arm's cut (five words pushed): `rbx` = h, `rbp` = c. -/
def Arm {V : Tables2} (m dd : Nat) (x : GnArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 40 s ∧ s.regs.rbx.toBitVec.toNat = hOf t ∧ s.regs.rbp.toBitVec.toNat = cOf t

/-- The common register facts of the application arm's cuts (three words pushed): `rbx`, `rbp` the caller's. -/
def ArmA {V : Tables2} (m dd : Nat) (x : GnArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 24 s ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp

def cuts (V : Tables2) (m dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .miss => "ctx_gn__walk" | .notapp => "ctx_gn__notapp"
    | .appF .. => "ctx_gn__app_f" | .appA .. => "ctx_gn__app_a"
    | .bin .. => "ctx_gn__bin" | .binT .. => "ctx_gn__bin_t" | .binB .. => "ctx_gn__bin_b" | .binE .. => "ctx_gn__bin_e"
    | .lett .. => "ctx_gn__let" | .letT .. => "ctx_gn__let_t" | .letV .. => "ctx_gn__let_v"
    | .letB .. => "ctx_gn__let_b" | .letE .. => "ctx_gn__let_e" | .proj => "ctx_gn__proj" | .out .. => "ctx_gn__out5"
    | .outA .. => "ctx_gn__out" | .out2 .. => "ctx_gn__out2"
  pre
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s ∧
        s.regs.rdx.toBitVec = keyOf x t ∧ s.regs.rcx.toBitVec = pl ∧
        s.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (hOf t) 0#32).setWidth 8 ∧
        (∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty))
    | .notapp => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        s.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (hOf t) 0#32).setWidth 8 ∧
        x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        (∀ v, x.st.viewE? (hOf t) = some v → tagOf (.e v) ≠ 2 ∧ tagOf (.e v) ≠ 5)
    | .appF f a ls => fun s => ArmA m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        clEnterF2 x.d x.vs f (cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .appA f a f' st1 ls => fun s => ArmA m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        clEnterF2 x.d x.vs f (cOf t) x.st = some (f', st1) ∧ s.regs.r12.toBitVec.toNat = f' ∧
        clEnterF2 x.d x.vs a (cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        s.regs.rax.toBitVec.toNat = hOf t ∧
        Ext st1 ls.st ∧ (ls.st.decodeE f').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .bin ty b => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b))
    | .binT ty b ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b)) ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .binB ty b ty' st1 ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b)) ∧
        cOf t + 1 < absLim ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        clEnterF2 x.d x.vs b (cOf t + 1) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .binE ty b ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b)) ∧
        s.regs.rsi.toBitVec.toNat = cOf t + 1 ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (s.regs.r12.toBitVec.toNat, ls.st) ∧ s.regs.r12.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .lett ty v b => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        x.st.viewE? (hOf t) = some (.letE ty v b)
    | .letT ty v b ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .letV ty v b ty' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        clEnterF2 x.d x.vs v (cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .letB ty v b ty' v' st1 st2 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        cOf t + 1 < absLim ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (ty', st1) ∧ clEnterF2 x.d x.vs v (cOf t) st1 = some (v', st2) ∧
        s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 ∧
        clEnterF2 x.d x.vs b (cOf t + 1) st2 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ Ext st2 ls.st ∧ (ls.st.decodeE ty').isSome ∧ (ls.st.decodeE v').isSome ∧
        ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
    | .letE ty v b ty' v' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        s.regs.rsi.toBitVec.toNat = cOf t + 1 ∧
        clEnterF2 x.d x.vs ty (cOf t) x.st = some (ty', st1) ∧ clEnterF2 x.d x.vs v (cOf t) st1 = some (v', ls.st) ∧
        s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 ∧ Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ (ls.st.decodeE v').isSome ∧
        ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
    | .proj => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        ∃ sn i e, x.st.viewE? (hOf t) = some (.proj sn i e)
    | .out r ls => fun s => Frame m dd x t 40 s ∧
        clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (r, ls.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .outA r ls => fun s => ArmA m dd x t s ∧
        clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (r, ls.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .out2 r ls => fun s => Frame m dd x t 16 s ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (r, ls.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
  mem
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnC V m dd).pre x t.noMem ∗ R))
    | .notapp | .bin .. | .lett .. | .proj => fun _ => SepProp.Satisfies (Mem2 dd x pl R ra t)
    | .appF _ _ ls | .appA _ _ _ _ ls | .outA _ ls => fun _ => SepProp.Satisfies (Mem3 dd x pl R ra t ls)
    | .out2 _ ls => fun _ => SepProp.Satisfies (Mem2L dd x pl R ra t ls)
    | .binT _ _ ls | .binB _ _ _ _ ls | .binE _ _ ls | .letE _ _ _ _ _ _ ls | .letT _ _ _ ls | .letV _ _ _ _ _ ls
    | .letB _ _ _ _ _ _ _ ls | .out _ ls => fun _ => SepProp.Satisfies (Mem5 dd x pl R ra t ls)
  meas
    | .miss => fun _ => 21 | .notapp => fun _ => 19 | .bin .. => fun _ => 18 | .lett .. => fun _ => 18
    | .proj => fun _ => 18
    | .appF .. => fun _ => 10 | .appA .. => fun _ => 9
    | .binT .. => fun _ => 11 | .binE .. => fun _ => 10 | .binB .. => fun _ => 9
    | .letT .. => fun _ => 12 | .letV .. => fun _ => 11 | .letE .. => fun _ => 10 | .letB .. => fun _ => 9
    | .out .. => fun _ => 2 | .outA .. => fun _ => 2 | .out2 .. => fun _ => 1

inductive FCut
  | entry
  | fvar
  | num
  | fvb (j : Nat)
  | over

def fcuts (V : Tables2) (m dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts FCut where
  lab
    | .entry => "ctx_gn" | .fvar => "ctx_gn__fvar" | .num => "ctx_gn__num" | .fvb .. => "ctx_gn__fvb" | .over => "ctx_gn__over"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s
    | .fvar => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s ∧ ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty)
    | .num => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s ∧ ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) ∧
        (farNum i = true ∨ x.vs.idxOf? (hOf t) = none)
    | .fvb j => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s ∧ s.regs.rcx.toBitVec.toNat = j ∧ s.regs.rdx.toBitVec.toNat = x.vs.length ∧ j < x.vs.length ∧
        clGoF2 x.d x.vs (hOf t) (cOf t) x.st = x.st.internE2 (.bvar (cOf t + (x.vs.length - 1 - j)))
    | .over => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s ∧
        s.regs.rdx.toBitVec = keyOf x t ∧ PlOK s.regs.rcx.toBitVec ∧
        (∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty))
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnC V m dd).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 22 | .fvar => fun _ => 21 | .num => fun _ => 20 | .fvb .. => fun _ => 19 | .over => fun _ => 19

inductive MCut
  | miss

def mcuts (V : Tables2) (m dd : Nat) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts MCut where
  lab | .miss => "ctx_gn__miss"
  pre
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGnC V m dd).args x s ∧ (ctxGnC V m dd).acc x s ∧
        StackOK dd s ∧
        s.regs.rdx.toBitVec = keyOf x t ∧ s.regs.rcx.toBitVec = pl ∧
        s.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (hOf t) 0#32).setWidth 8 ∧
        (∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty))
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnC V m dd).pre x t.noMem ∗ R))
  meas _ := fun _ => 18

/-- **What the regions assume**: the other tables' keep lemmas and declaration words, the walk itself at the
reservations `dd - 48` (below the five-word frames) and `dd - 32` (below the application arm's three words; the
induction hypothesis), the makers at the reservation `mk`. -/
structure Callees (V : Tables2) (mk dd : Nat) : Prop where
  keep : TablesKeep2 V
  decl : VDecl V
  go : 48 ≤ dd → Whole.MeetsW (ctxGnC V mk (dd - 48)) (GnBack (dd - 48)) (dd - 48) (Kraken.Labels.label! "ctx_gn")
  go32 : 32 ≤ dd → Whole.MeetsW (ctxGnC V mk (dd - 32)) (GnBack (dd - 32)) (dd - 32) (Kraken.Labels.label! "ctx_gn")
  old : (ctxGnOldC V mk (dd - 48)).Meets (dd - 48) (Kraken.Labels.label! "ctx_gn_old")
  app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app")
  lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam")
  pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi")
  bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar")
  lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")
  place : ConLecheX86.F2.Prove.Ctx.ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place")
  look : Wn.Key.KLookRuns
  res : 16 ≤ mk

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem ctxGnC_pre (V : Tables2) (mk dd : Nat) (x : GnArgs V) (t : MachineData) :
    (ctxGnC V mk dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) := rfl

end ConLecheX86.F2.Prove.Walk.CtxGn
