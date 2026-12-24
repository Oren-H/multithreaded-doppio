import ConLecheX86.F2.Prove.Walk.CtxGoC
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

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area, the words of the largest places. -/
structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)
  pw : PW

variable [XHost]

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st`, the image grew from `x.img`, the area keeps its length, the memo invariant at the NEW store, the stamps, the
other kinds' live slots. -/
structure LS.OK {V : Tables2} (x : CtxArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  memo : MemoOK (ClP x.d x.vs ls.st) absWalkKind x.gen ls.ws
  stamps : StampsLe x.gen ls.ws
  live : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ls.ws
  ptop : ls.pw.fix = x.pw.fix
  plc : PwOK ls.st x.opened ls.pw

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : CtxArgs V) : LS V := ⟨x.st, x.img, x.vi, x.ws, x.pw⟩

/-- The visit's key and slot word (the text's `rdx` and `rcx` at `ctx_go__miss`). The slot word is the slot's address
less the kind's area offset `2097152` (`WM_OFF_ABS`): every access to the slot carries the offset in its displacement
(`2097152(%rcx)`, `2097160(%rcx)`, `2097164(%rcx)`), and the word is what the walk pushes across its recursion. -/
def keyOf (t : MachineData) : BitVec 64 := absKey t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat

def slotIx (t : MachineData) : Nat := kslot absWalkKind (slotOf (keyOf t))

def slotAddr {V : Tables2} (x : CtxArgs V) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * slotIx t) - 2097152#64

/-- The registers at a cut below the frame (`n` bytes pushed): the stack pointer, the callee-saved registers the
walk keeps (`r13 r14 r15`), DF, `Kept`, the access facts, the stack bound of the entry. -/
def Frame {V : Tables2} (m dd : Nat) (x : CtxArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat ∧ 48 + m ≤ x.lim.toNat ∧
  t.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ (x.vs.length < 2 ^ 32 ∧ Nest x t.regs.r14.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) ∧
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < absLim ∧
  (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
  fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ WrOK x.wbase (8 * aWords) ∧
  x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StackOK dd t ∧ StoreImgOK2 x.st x.img ∧ dd < 2 ^ 64

/-- The words a compound arm pushed, below the return cell: key, slot address, the caller's rbx rbp r12. -/
def Pushed5 {V : Tables2} (x : CtxArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The two words of `ctx_go__miss` (before the arm's own pushes). -/
def Pushed2 {V : Tables2} (x : CtxArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t)

/-- The store, the other tables and the walk words of a ghost state. -/
def LSCells {V : Tables2} (x : CtxArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗
    CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws x.low x.cw ls.pw

/-- The memory at a cut of a compound arm: the return cell, the five pushed words, the rest of the grant, the
ghost state's cells, the caller's frame. -/
def Mem5 {V : Tables2} (dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed5 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (LSCells x t ls ∗ R)

/-- The memory at `ctx_go__notapp` (two words pushed, the entry's ghost state). -/
def Mem2 {V : Tables2} (dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t (LS.ofArgs x) ∗ R)

/-- The words the application arm pushed, below the return cell: key, slot address, the caller's r12. -/
def Pushed3 {V : Tables2} (x : CtxArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The memory at a cut of the application arm: the return cell, the three pushed words, the rest of the grant,
the ghost state's cells, the caller's frame. -/
def Mem3 {V : Tables2} (dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗ (LSCells x t ls ∗ R)

/-- The memory at `ctx_go__out2` (key and slot address pushed, the ghost state `ls`). -/
def Mem2L {V : Tables2} (dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t ls ∗ R)

/-- The visited handle and cursor. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev cOf (t : MachineData) : Nat := t.regs.rsi.toBitVec.toNat

inductive Cut (V : Tables2)
  | miss
  | notapp
  | appF (f a : Nat) (ls : LS V)
  | appA (f a f' : Nat) (st1 : Store) (ls : LS V)
  | bin (ty b : Nat)
  | binT (ty b : Nat) (ls : LS V)
  | binB (ty b ty' : Nat) (st1 : Store) (ls : LS V)
  | lett (ty v b : Nat)
  | letT (ty v b : Nat) (ls : LS V)
  | letV (ty v b ty' : Nat) (st1 : Store) (ls : LS V)
  | letB (ty v b ty' v' : Nat) (st1 st2 : Store) (ls : LS V)
  | proj
  | out (r : Nat) (ls : LS V)
  | outA (r : Nat) (ls : LS V)
  | out2 (r : Nat) (ls : LS V)

/-- The common register facts of a compound arm's cut (five words pushed): `rbx` = h, `rbp` = c. -/
def Arm {V : Tables2} (m dd : Nat) (x : CtxArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 40 s ∧ s.regs.rbx.toBitVec.toNat = hOf t ∧ s.regs.rbp.toBitVec.toNat = cOf t

/-- The common register facts of the application arm's cuts (three words pushed): `rbx`, `rbp` the caller's. -/
def ArmA {V : Tables2} (m dd : Nat) (x : CtxArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 24 s ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp

def cuts (V : Tables2) (m dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .miss => "ctx_go__walk" | .notapp => "ctx_go__notapp"
    | .appF .. => "ctx_go__app_f" | .appA .. => "ctx_go__app_a"
    | .bin .. => "ctx_go__bin" | .binT .. => "ctx_go__bin_t" | .binB .. => "ctx_go__bin_b"
    | .lett .. => "ctx_go__let" | .letT .. => "ctx_go__let_t" | .letV .. => "ctx_go__let_v"
    | .letB .. => "ctx_go__let_b" | .proj => "ctx_go__proj" | .out .. => "ctx_go__out5"
    | .outA .. => "ctx_go__out" | .out2 .. => "ctx_go__out2"
  pre
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGoC V m dd).args x s ∧ (ctxGoC V m dd).acc x s ∧
        StackOK dd s ∧
        s.regs.rdx.toBitVec = keyOf t ∧ s.regs.rcx.toBitVec = slotAddr x t ∧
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
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGoC V m dd).pre x t.noMem ∗ R))
    | .notapp | .bin .. | .lett .. | .proj => fun _ => SepProp.Satisfies (Mem2 dd x R ra t)
    | .appF _ _ ls | .appA _ _ _ _ ls | .outA _ ls => fun _ => SepProp.Satisfies (Mem3 dd x R ra t ls)
    | .out2 _ ls => fun _ => SepProp.Satisfies (Mem2L dd x R ra t ls)
    | .binT _ _ ls | .binB _ _ _ _ ls | .letT _ _ _ ls | .letV _ _ _ _ _ ls
    | .letB _ _ _ _ _ _ _ ls | .out _ ls => fun _ => SepProp.Satisfies (Mem5 dd x R ra t ls)
  meas
    | .miss => fun _ => 21 | .notapp => fun _ => 19 | .bin .. => fun _ => 18 | .lett .. => fun _ => 18
    | .proj => fun _ => 18
    | .appF .. => fun _ => 10 | .appA .. => fun _ => 9
    | .binT .. => fun _ => 10 | .binB .. => fun _ => 9
    | .letT .. => fun _ => 11 | .letV .. => fun _ => 10 | .letB .. => fun _ => 9
    | .out .. => fun _ => 2 | .outA .. => fun _ => 2 | .out2 .. => fun _ => 1

/-- The cuts in front of the walk: the entry, the three of a variable, the question to the table of the largest places (`ctx_go__miss`). -/
inductive FCut
  | entry
  | fvar
  | num
  | fvb (j : Nat)
  | miss

/-- The cut table in front of the walk. The walk itself (`cuts`) is entered by a run of its own from `ctx_go__walk`, at the ghost values with the table's words of that moment. -/
def fcuts (V : Tables2) (m dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts FCut where
  lab
    | .entry => "ctx_go" | .fvar => "ctx_go__fvar" | .num => "ctx_go__num" | .fvb .. => "ctx_go__fvb" | .miss => "ctx_go__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGoC V m dd).args x s ∧ (ctxGoC V m dd).acc x s ∧
        StackOK dd s
    | .fvar => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGoC V m dd).args x s ∧ (ctxGoC V m dd).acc x s ∧
        StackOK dd s ∧ ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty)
    | .num => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGoC V m dd).args x s ∧ (ctxGoC V m dd).acc x s ∧
        StackOK dd s ∧ ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) ∧
        (farNum i = true ∨ x.vs.idxOf? (hOf t) = none)
    | .fvb j => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGoC V m dd).args x s ∧ (ctxGoC V m dd).acc x s ∧
        StackOK dd s ∧ s.regs.rcx.toBitVec.toNat = j ∧ s.regs.rdx.toBitVec.toNat = x.vs.length ∧ j < x.vs.length ∧
        clGoF2 x.d x.vs (hOf t) (cOf t) x.st = x.st.internE2 (.bvar (cOf t + (x.vs.length - 1 - j)))
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctxGoC V m dd).args x s ∧ (ctxGoC V m dd).acc x s ∧
        StackOK dd s ∧
        s.regs.rdx.toBitVec = keyOf t ∧ s.regs.rcx.toBitVec = slotAddr x t ∧
        s.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (hOf t) 0#32).setWidth 8 ∧
        (∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty))
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGoC V m dd).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 22 | .fvar => fun _ => 21 | .num => fun _ => 20 | .fvb .. => fun _ => 19 | .miss => fun _ => 18

/-- **What the regions assume**: the other tables' keep lemmas and declaration words, the walk itself at the
reservations `dd - 48` (below the five-word frames) and `dd - 32` (below the application arm's three words; the
induction hypothesis), the makers at the reservation `mk`. -/
structure Callees (V : Tables2) (mk dd : Nat) : Prop where
  keep : TablesKeep2 V
  decl : VDecl V
  go : 48 ≤ dd → (ctxGoC V mk (dd - 48)).Meets (dd - 48) (Kraken.Labels.label! "ctx_go")
  go32 : 32 ≤ dd → (ctxGoC V mk (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "ctx_go")
  app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app")
  lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam")
  pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi")
  bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar")
  lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")
  place : ConLecheX86.F2.Prove.Ctx.ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place")
  res : 16 ≤ mk

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem ctxGoC_pre (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (t : MachineData) :
    (ctxGoC V mk dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw) := rfl

end ConLecheX86.F2.Prove.Walk.CtxGo
