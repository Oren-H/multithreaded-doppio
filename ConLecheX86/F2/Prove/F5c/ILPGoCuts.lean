import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.KeepC
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.ILPGoFacts
import ConLecheX86.F2.Prove.F5c.ILPTab
import ConLecheX86.Prove.F5c.ILPGoCuts
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc kILP WalkCells StackCells StackFit LvOK)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb)

namespace ConLecheX86.F2.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c

variable [XHost]

/-- **The walk's contract below the bound `N`**: `ilpGoKC` for an entry whose stack pointer lies below `lo + N`. -/
def goCb (V : Tables2) (N : Nat) : Contract (LPArgs V) :=
  { ilpGoKC V with args := fun x t => (ilpGoKC V).args x t ∧ t.regs.rsp.toBitVec.toNat < x.lo.toNat + N }

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : LPArgs V) : LS V := ⟨x.st, x.img, x.vi, x.ws⟩

/-- **The model's state of a ghost state**: its store and the table its area holds at the call's generation. -/
def LS.ms {V : Tables2} (x : LPArgs V) (ls : LS V) : ILPS := { st := ls.st, tab := lpTabOf x.gen ls.ws }

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st` by a store step, the area keeps its length, the stamps, the table's results decode, the live slots of kind 0
are the call's (the walk writes kind 14). -/
structure LS.OK {V : Tables2} (x : LPArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  step : StoreStep2 x.st ls.st x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  stamps : StampsLe x.gen ls.ws
  tab : LPTabDec ls.st (lpTabOf x.gen ls.ws)
  live : LiveFrom 0 x.gen x.ws x.gen ls.ws

/-- The visited handle. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat

/-- The visit's slot (kind 14) and its address (the text's `rcx` after the probe's arithmetic). -/
def slotIx (t : MachineData) : Nat := kslot kILP (slotOf t.regs.rdi.toBitVec)

/-- The visit's slot address without kind 14's offset (the text's `rcx` at `inst_lparams_go__miss`, which reads
and writes the slot at `+14680064`, `+14680072`, `+14680076`). -/
def slotAddr {V : Tables2} (x : LPArgs V) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec)

/-- The probe's answer at the entry's model state (`none`: a miss). -/
abbrev hitM {V : Tables2} (x : LPArgs V) (t : MachineData) : Option Handle :=
  (LS.ms x (LS.ofArgs x)).hit (hOf t)

/-- The frame of a visit: the key, the slot address, the caller's r13, the four locals (`w0` = `0(%rsp)`). -/
def Pushed {V : Tables2} (x : LPArgs V) (t : MachineData) (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  Frame7 t t.regs.rdi.toBitVec (slotAddr x t) t.regs.r13.toBitVec w3 w2 w1 w0

/-- The store, the other tables, the lists, the limit word and the walk words of a ghost state. -/
def LSCells {V : Tables2} (x : LPArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws

/-- The memory at a cut inside the frame: the return cell, the frame, the stack area below it, the ghost state's
cells, the caller's frame. -/
def Mem7 {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
    (LSCells x t ls ∗ R)

def Frame3 (t : MachineData) (a1 a2 a3 : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ a1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a2) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a3)

/-- The frame of a visit without the room: the key, the slot address, the caller's `r13`. -/
def Pushed3 {V : Tables2} (x : LPArgs V) (t : MachineData) : SepProp :=
  Frame3 t t.regs.rdi.toBitVec (slotAddr x t) t.regs.r13.toBitVec

/-- The memory at a cut of the three-word frame: the return cell, the frame, the stack area below it, the ghost
state's cells, the caller's frame. -/
def Mem3 {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
    (LSCells x t ls ∗ R)

/-- The memory in the const arm's loop: the frame (`w0` = n, `w1` = vs, `w2` = i, `w3` = need), the buffer's u32
cells, the stack area below the buffer. -/
def MemLoop {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (n vs i need : Nat) (cells : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    Pushed x t (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs) (BitVec.ofNat 64 i) (BitVec.ofNat 64 need) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (bufAt t need) cells) ∗ StackCells x.lo (bufAt t need) ∗
    (LSCells x t ls ∗ R)

/-- The entry's facts, at every cut. -/
def Facts (V : Tables2) (N : Nat) (x : LPArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (goCb V N).args x t ∧ (goCb V N).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers at a cut past the guard, `n` bytes below the entry's stack pointer: the family registers
(`rbx rbp r12`), `r14 r15`, DF, `Kept`, the entry's facts, the guard passed. -/
def Frame (V : Tables2) (N : Nat) (x : LPArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Facts V N x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- At an arm's cut: the frame pushed (56 bytes), `r13` = the visited handle, the probe missed. -/
def Arm (V : Tables2) (N : Nat) (x : LPArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame V N x t 56 s ∧ s.regs.r13.toBitVec = t.regs.rdi.toBitVec ∧ hitM x t = none

def Front (V : Tables2) (N : Nat) (x : LPArgs V) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ Facts V N x t

/-- At a cut of the app arm before its first call: the three words pushed (24 bytes), `r13` = the visited handle,
the probe missed. -/
def Arm3 (V : Tables2) (N : Nat) (x : LPArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame V N x t 24 s ∧ s.regs.r13.toBitVec = t.regs.rdi.toBitVec ∧ hitM x t = none

/-- The model's walk at a child (the cutoff, then the walk), from a model state. -/
noncomputable abbrev enterM {V : Tables2} (x : LPArgs V) (c : Handle) (s : ILPS) : Option (Handle × ILPS) :=
  instLPEnterTF2 x.L.ksL x.L.vsL c s

inductive Cut (V : Tables2)
  | entry
  | miss
  | app (f a : Nat)
  | appF (f a : Nat) (ls : LS V)
  | appA (f a f' : Nat) (s1 : ILPS) (ls : LS V)
  | appT (f a f' a' : Nat) (s1 : ILPS) (ls : LS V)
  | const (n vs : Nat) (w0 w1 w2 w3 : BitVec 64)
  | constLoop (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V)
  | constMk (n vs vs' : Nat) (ls : LS V) (w2 w3 : BitVec 64)
  | sort (u : Nat) (w0 w1 w2 w3 : BitVec 64)
  | bin (ty b : Nat) (w0 w1 w2 w3 : BitVec 64)
  | binT (ty b : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | binB (ty b ty' : Nat) (s1 : ILPS) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | fvar (idx ty : Nat) (w0 w1 w2 w3 : BitVec 64)
  | fvarT (idx ty : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | lett (ty v b : Nat) (w0 w1 w2 w3 : BitVec 64)
  | letT (ty v b : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | letV (ty v b ty' : Nat) (s1 : ILPS) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | letB (ty v b ty' v' : Nat) (s1 s2 : ILPS) (ls : LS V) (w2 w3 : BitVec 64)
  | proj (sn i e : Nat) (w0 w1 w2 w3 : BitVec 64)
  | projE (sn i e : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | out (r : Nat) (ls : LS V)

/-- What a child's walk left at a join after it: the model's answer `r` (the register's value) from the model state
`s0` to the ghost state's, the ghost state OK, the answer decodes there. -/
def Child {V : Tables2} (x : LPArgs V) (S : BitVec 64) (c : Nat) (s0 : ILPS) (r : Nat) (ls : LS V) : Prop :=
  enterM x c s0 = some (r, LS.ms x ls) ∧ r < 2 ^ 32 ∧ LS.OK x S ls ∧ (ls.st.decodeE r).isSome

def cuts (V : Tables2) (N : Nat) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_lparams_go" | .miss .. => "inst_lparams_go__miss"
    | .app .. => "inst_lparams_go__app" | .appF .. => "inst_lparams_go__app_f"
    | .appA .. => "inst_lparams_go__app_a" | .appT .. => "inst_lparams_go__ntab"
    | .const .. => "inst_lparams_go__const" | .constLoop .. => "inst_lparams_go__const_loop"
    | .constMk .. => "inst_lparams_go__const_mk"
    | .sort .. => "inst_lparams_go__sort"
    | .bin .. => "inst_lparams_go__bin" | .binT .. => "inst_lparams_go__bin_t" | .binB .. => "inst_lparams_go__bin_b"
    | .fvar .. => "inst_lparams_go__fvar" | .fvarT .. => "inst_lparams_go__fvar_t"
    | .lett .. => "inst_lparams_go__let" | .letT .. => "inst_lparams_go__let_t"
    | .letV .. => "inst_lparams_go__let_v" | .letB .. => "inst_lparams_go__let_b"
    | .proj .. => "inst_lparams_go__proj" | .projE .. => "inst_lparams_go__proj_e"
    | .out .. => "inst_lparams_go__out"
  pre
    | .entry => fun s => s = t ∧ Facts V N x t
    | .miss => fun s => Front V N x t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rcx.toBitVec = slotAddr x t ∧
        s.regs.r13 = t.regs.r13 ∧ hitM x t = none
    | .app f a => fun s => Arm3 V N x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧ a < hOf t
    | .appF f a ls => fun s => Arm3 V N x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧ a < hOf t ∧
        Child x t.regs.r14.toBitVec f (LS.ms x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .appA f a f' s1 ls => fun s => Frame V N x t 24 s ∧ s.regs.r13.toBitVec.toNat = f' ∧ hitM x t = none ∧
        x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧
        a < hOf t ∧ enterM x f (LS.ms x (LS.ofArgs x)) = some (f', s1) ∧ f' < 2 ^ 32 ∧ GrowsTo x.st f' s1.st ∧
        Child x t.regs.r14.toBitVec a s1 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st
    | .appT f a f' a' s1 ls => fun s => Frame V N x t 24 s ∧ s.regs.r9.toBitVec = pack f' a' ∧
        ls.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧ hitM x t = none ∧
        x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧
        a < hOf t ∧ enterM x f (LS.ms x (LS.ofArgs x)) = some (f', s1) ∧ f' < 2 ^ 32 ∧ GrowsTo x.st f' s1.st ∧
        Child x t.regs.r14.toBitVec a s1 a' ls ∧ Ext s1.st ls.st
    | .const n vs .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.const n vs)
    | .constLoop n vs hs need i cells ls => fun s =>
        s.regs.rsp.toBitVec = bufAt t need ∧ s.regs.r13.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        Facts V N x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ hitM x t = none ∧
        x.st.viewE? (hOf t) = some (.const n vs) ∧ x.st.hasLP vs = true ∧ x.st.viewLs? vs = some hs ∧
        hs.length < 2 ^ 32 ∧ need = 16 * ((4 * hs.length + 15) / 16) ∧
        x.lim.toNat + need + 56 ≤ t.regs.rsp.toBitVec.toNat ∧
        i ≤ hs.length ∧ 4 * cells.length = need ∧
        substLsWF2 x.L.ksL x.L.vsL x.st (hs.take i) = some ((cells.take i).map (·.toNat), ls.st) ∧
        (∀ c ∈ cells.take i, (ls.st.decodeL c.toNat).isSome) ∧ LS.OK x t.regs.r14.toBitVec ls ∧ ls.ws = x.ws
    | .constMk n vs vs' ls .. => fun s => Frame V N x t 56 s ∧ hitM x t = none ∧
        x.st.viewE? (hOf t) = some (.const n vs) ∧
        substLsNodeWMkF2 x.st x.L.ksL x.L.vsL vs = some (vs', ls.st) ∧ vs' < 2 ^ 32 ∧
        (ls.st.decodeLs vs').isSome ∧ LS.OK x t.regs.r14.toBitVec ls ∧ ls.ws = x.ws
    | .sort u .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.sort u)
    | .bin ty b .. => fun s => Arm V N x t s ∧ IsBin x.st (hOf t) ty b ∧ ty < hOf t ∧ b < hOf t
    | .binT ty b ls .. => fun s => Arm V N x t s ∧ IsBin x.st (hOf t) ty b ∧ ty < hOf t ∧ b < hOf t ∧
        Child x t.regs.r14.toBitVec ty (LS.ms x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .binB ty b ty' s1 ls .. => fun s => Arm V N x t s ∧ IsBin x.st (hOf t) ty b ∧ ty < hOf t ∧ b < hOf t ∧
        enterM x ty (LS.ms x (LS.ofArgs x)) = some (ty', s1) ∧ ty' < 2 ^ 32 ∧ GrowsTo x.st ty' s1.st ∧
        Child x t.regs.r14.toBitVec b s1 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st
    | .fvar idx ty .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.fvar idx ty) ∧ ty < hOf t
    | .fvarT idx ty ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.fvar idx ty) ∧ ty < hOf t ∧
        Child x t.regs.r14.toBitVec ty (LS.ms x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .lett ty v b .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧ ty < hOf t ∧
        v < hOf t ∧ b < hOf t
    | .letT ty v b ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧ ty < hOf t ∧
        v < hOf t ∧ b < hOf t ∧
        Child x t.regs.r14.toBitVec ty (LS.ms x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .letV ty v b ty' s1 ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ty < hOf t ∧ v < hOf t ∧ b < hOf t ∧ enterM x ty (LS.ms x (LS.ofArgs x)) = some (ty', s1) ∧
        ty' < 2 ^ 32 ∧ GrowsTo x.st ty' s1.st ∧ Child x t.regs.r14.toBitVec v s1 s.regs.rax.toBitVec.toNat ls ∧
        Ext s1.st ls.st
    | .letB ty v b ty' v' s1 s2 ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ty < hOf t ∧ v < hOf t ∧ b < hOf t ∧ enterM x ty (LS.ms x (LS.ofArgs x)) = some (ty', s1) ∧
        enterM x v s1 = some (v', s2) ∧ ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧
        GrowsTo x.st ty' s1.st ∧ GrowsTo s1.st v' s2.st ∧
        Child x t.regs.r14.toBitVec b s2 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st ∧ Ext s2.st ls.st
    | .proj sn i e .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.proj sn i e) ∧ e < hOf t
    | .projE sn i e ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.proj sn i e) ∧ e < hOf t ∧
        Child x t.regs.r14.toBitVec e (LS.ms x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .out r ls => fun s => Frame V N x t 24 s ∧
        instLPGoTF2 x.L.ksL x.L.vsL (hOf t) (LS.ms x (LS.ofArgs x)) = some (r, (LS.ms x ls).put (hOf t) r) ∧
        s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goCb V N).pre x t.noMem ∗ R))
    | .miss => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws ∗ R))
    | .app _ _ => fun _ => SepProp.Satisfies (Mem3 x R ra t (LS.ofArgs x))
    | .appF _ _ ls | .appA _ _ _ _ ls | .appT _ _ _ _ _ ls | .out _ ls => fun _ => SepProp.Satisfies (Mem3 x R ra t ls)
    | .const _ _ w0 w1 w2 w3 | .sort _ w0 w1 w2 w3 | .bin _ _ w0 w1 w2 w3
    | .fvar _ _ w0 w1 w2 w3 | .lett _ _ _ w0 w1 w2 w3 | .proj _ _ _ w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t (LS.ofArgs x) w0 w1 w2 w3)
    | .binT _ _ ls w0 w1 w2 w3 | .fvarT _ _ ls w0 w1 w2 w3
    | .letT _ _ _ ls w0 w1 w2 w3 | .projE _ _ _ ls w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls w0 w1 w2 w3)
    | .binB _ _ f' _ ls w1 w2 w3 | .letV _ _ _ f' _ ls w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 f') w1 w2 w3)
    | .letB _ _ _ ty' v' _ _ ls w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 ty') (BitVec.ofNat 64 v') w2 w3)
    | .constMk n _ vs' ls w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs') w2 w3)
    | .constLoop n vs _ need i cells ls => fun _ => SepProp.Satisfies (MemLoop x R ra t ls n vs i need cells)
  meas
    | .entry => fun _ => 2 ^ 36 | .miss => fun _ => 2 ^ 35 | .const .. => fun _ => 2 ^ 34
    | .constLoop _ _ _ _ i _ _ => fun _ => 2 ^ 33 - i | .constMk .. => fun _ => 30
    | .app .. | .sort .. | .bin .. | .fvar .. | .lett .. | .proj .. => fun _ => 40
    | .letT .. => fun _ => 26
    | .appF .. | .binT .. | .fvarT .. | .letV .. | .projE .. => fun _ => 25
    | .appA .. | .binB .. | .letB .. => fun _ => 24
    | .appT .. => fun _ => 23
    | .out .. => fun _ => 1

/-- **What the regions assume**: the callees and the walk itself below the bound (the induction
hypothesis). -/
structure Hyps (V : Tables2) (dm N : Nat) : Prop where
  callees : Callees V dm
  go : ∀ N', N' < N → (goCb V N').Meets 0 (Kraken.Labels.label! "inst_lparams_go")

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem goCb_pre (V : Tables2) (N : Nat) (x : LPArgs V) (t : MachineData) :
    (goCb V N).pre x t.noMem = LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
      x.gen x.ws := rfl

/-! ## The function's ends -/

/-- A give-up of the walk (the guard, a callee's give-up). -/
theorem go_exh {V : Tables2} {N : Nat} {x : LPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (goCb V N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

/-- The walk's return: the model's answer and table, the new images, the area. -/
theorem go_ret {V : Tables2} {N : Nat} {x : LPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLPGoTF2 x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat { st := x.st, tab := lpTabOf x.gen x.ws } =
        some (st.regs.rax.toBitVec.toNat, { st := st', tab := lpTabOf x.gen ws' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe x.gen ws' ∧ LPTabDec st' (lpTabOf x.gen ws') ∧ LiveFrom 0 x.gen x.ws x.gen ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' x.gen ws' ∗ R)) :
    (goCb V N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (SepProp.pure_intro hres))))

/-! ## Ghost states -/

/-- The callee's ghost value at a recursive call from the ghost state `ls`. -/
def LPArgs.at {V : Tables2} (x : LPArgs V) (ls : LS V) : LPArgs V :=
  { x with st := ls.st, img := ls.img, vi := ls.vi, ws := ls.ws }

theorem LS.OK.ofArgs {V : Tables2} {x : LPArgs V} {S : BitVec 64} (hpre : LPPre x)
    (htab : LPTabDec x.st (lpTabOf x.gen x.ws)) (hvacc : V.acc S x.vi) : LS.OK x S (LS.ofArgs x) :=
  ⟨hpre.1, hpre.2.1, hvacc, StoreStep.refl _ _, Ext.refl _, hpre.2.2.2.1, hpre.2.2.2.2.2, htab,
    LiveFrom.refl 0 x.gen x.ws⟩

/-- After a maker call that interned one node by the makers' model `intern2` (the other tables' image changed by
the call, the area not). -/
theorem LS.OK.ofMk {V : Tables2} {x : LPArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {v : NodeE} {r : Handle} {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hk : ls.st.KidsOK (.e v)) (hi : ls.st.intern2 (.e v) = some (r, st')) (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hg : Grow2 ls.img img')
    (hf : ∀ w ∈ cacheWords2 (.e v), Fresh02 ls.img img' r w) :
    LS.OK x S ⟨st', img', vi', ls.ws⟩ := by
  have hwf := hls.img.wf
  have hx : Ext ls.st st' := Facts.intern_ext hwf hi
  exact ⟨hok, hvok, hvacc,
    StoreStep.trans hls.step hls.img hx (StoreStep.of_intern hwf hk hls.img hi hg hf) hls.ext,
    Ext.trans hls.ext hx, hls.len, hls.stamps, hls.tab.ext hx, hls.live⟩

/-- After `lvl_subst` or `st_mk_llist` (a store step of their own). -/
theorem LS.OK.ofStep {V : Tables2} {x : LPArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hs : StoreStep2 ls.st st' ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.ws⟩ :=
  ⟨hok, hvok, hvacc, StoreStep.trans hls.step hls.img hx hs hls.ext, Ext.trans hls.ext hx, hls.len, hls.stamps,
    hls.tab.ext hx, hls.live⟩

/-- After a recursive call from `ls` (the callee's post at the ghost `LPArgs.at x ls`), given that the model's walk
grew the store (`hx`). -/
theorem LS.OK.ofGo {V : Tables2} {x : LPArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)} (hx : Ext ls.st st')
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi')
    (hs : StoreStep2 ls.st st' ls.img img') (hlen : ws'.length = aWords) (hsl : StampsLe x.gen ws')
    (htab : LPTabDec st' (lpTabOf x.gen ws')) (hlv : LiveFrom 0 x.gen ls.ws x.gen ws') :
    LS.OK x S ⟨st', img', vi', ws'⟩ :=
  ⟨hok, hvok, hvacc, StoreStep.trans hls.step hls.img hx hs hls.ext, Ext.trans hls.ext hx, hlen, hsl, htab,
    hls.live.trans hlv⟩

/-! ## The room given back -/

omit [XHost] in
/-- **The room's four words given back to the stack area**: the memory of a cut of the seven-word frame entails
the memory of the three-word frame at the same ghost state (the room's contents forgotten). -/
theorem mem7_mem3 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 : BitVec 64} (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat) :
    Mem7 x R ra t ls w0 w1 w2 w3 ⊢ Mem3 x R ra t ls := by
  have e1 : t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 32#64 - 8#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 40#64 - 8#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 48#64 - 8#64 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have n1 : x.lo.toNat + 8 ≤ (t.regs.rsp.toBitVec - 24#64).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have n2 : x.lo.toNat + 8 ≤ (t.regs.rsp.toBitVec - 32#64).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have n3 : x.lo.toNat + 8 ≤ (t.regs.rsp.toBitVec - 40#64).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have n4 : x.lo.toNat + 8 ≤ (t.regs.rsp.toBitVec - 48#64).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold Mem7 Mem3 Pushed Pushed3 Frame7 Frame3
  rw [ConLecheX86.Prove.F5c.ILPGo.stackCells_split n1, e1, ConLecheX86.Prove.F5c.ILPGo.stackCells_split n2, e2,
    ConLecheX86.Prove.F5c.ILPGo.stackCells_split n3, e3, ConLecheX86.Prove.F5c.ILPGo.stackCells_split n4, e4]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))) ?_
  xent

end ConLecheX86.F2.Prove.F5c.ILPGo
