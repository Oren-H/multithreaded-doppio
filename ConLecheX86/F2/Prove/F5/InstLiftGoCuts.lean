import ConLecheX86.Prove.F5.InstLiftGoCuts
import ConLecheX86.F2.Prove.F5.InstLiftGoC
import ConLecheX86.F2.Prove.F5.InstLiftGoModel
import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import Kraken.X64.Parser
import ConLecheX86.M3a.InstRevLink

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk (liftKind StampsLe LiveFrom aWords)
open ConLecheX86.Prove.F5.InstLift (ilKind)
open ConLecheX86.Prove.F5.InstLift.Go (hOf cOf)

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the generation,
the T14 area. -/
structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  gen : Gens
  ws : List (BitVec 64)

variable [XHost]

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st`, the image grew from `x.img`, the area keeps its length, the memo of kind 4 at the CURRENT store and
generation, the stamps, the other kinds' live slots (all but 3 and 4) since the entry. -/
structure LS.OK {V : Tables2} (x : GoArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  memo : ILMemo x.vs ls.st x.gen.nst ls.gen
  stamps : StampsLe ls.gen.walk ls.ws
  live : ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen.walk x.ws ls.gen.walk ls.ws

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : GoArgs V) : LS V := ⟨x.st, x.img, x.vi, x.gen, x.ws⟩

def keyOf {V : Tables2} (x : GoArgs V) (t : MachineData) : BitVec 64 := Walk.Wn.keyP t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.gen.nst.num

def PlOK (pl : BitVec 64) : Prop := ∃ i, Walk.Wn.IsPlace i ∧ pl = i.off

/-- The registers at a cut below the frame (`n` bytes pushed): the stack pointer, the callee-saved registers the
walk never writes (`r13 r14 r15`), DF, `Kept`, the entry's facts (stack bound, the visit, the access facts, the
range), and the entry's args and access facts whole; `P` is what is known of the depth. -/
def FrameAt {V : Tables2} (P : Prop) (m dd : Nat) (x : GoArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat ∧ 48 + m ≤ x.lim.toNat ∧
  hOf t < 2 ^ 32 ∧ P ∧ (x.st.decodeE (hOf t)).isSome ∧ lbrCut x.st (hOf t) (cOf t) = false ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ (WrOK x.wbase (8 * aWords) ∧ Walk.Wn.NumAcc t.regs.r14.toBitVec) ∧
  x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StackOK dd t ∧ StoreImgOK2 x.st x.img ∧ dd < 2 ^ 64 ∧
  (4 * x.cs.length ≤ x.top.toNat ∧ x.cs.length < 2 ^ 32) ∧ (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
  RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length) ∧
  (instLiftGoC V m dd).args x t ∧ (instLiftGoC V m dd).acc x t

/-- `FrameAt` past the variables' arm: the depth is below `satLbr`. -/
def Frame {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  FrameAt (cOf t < satLbr) m dd x t n s

/-- The words a compound arm pushed, below the return cell: key, slot address, the caller's rbx rbp r12. -/
def Pushed5 {V : Tables2} (x : GoArgs V) (pl : BitVec 64) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ pl) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The two words of `inst_lift_go__miss` (before the arm's own pushes). -/
def Pushed2 {V : Tables2} (x : GoArgs V) (pl : BitVec 64) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ pl)

/-- The store, the other tables, the walk words and the range of a ghost state. -/
def LSCells {V : Tables2} (x : GoArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗
    ILCells t.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗ ILRange t.regs.r14.toBitVec x.top x.cs

/-- The memory at a cut of a compound arm: the return cell, the five pushed words, the rest of the grant, the
ghost state's cells, the caller's frame. -/
def Mem5 {V : Tables2} (dd : Nat) (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed5 x pl t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (LSCells x t ls ∗ R)

/-- The memory at `inst_lift_go__notapp` and the arms' heads (two words pushed, the entry's ghost state). -/
def Mem2 {V : Tables2} (dd : Nat) (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed2 x pl t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 16) ∗ (LSCells x t (LS.ofArgs x) ∗ R)

/-- The memory at the entry, `bvar` and `miss` (nothing pushed, the entry's ghost state). -/
def Mem0 {V : Tables2} (dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    (LSCells x t (LS.ofArgs x) ∗ R)

inductive Cut (V : Tables2)
  | bvar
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

/-- The common register facts of a compound arm's cut (five words pushed): `rbx` = h, `rbp` = c. -/
def Arm {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 40 s ∧ s.regs.rbx.toBitVec.toNat = hOf t ∧ s.regs.rbp.toBitVec.toNat = cOf t

/-- The registers at a cut with nothing pushed past the guard (`bvar`, `miss`): the argument registers and the
callee-saved ones as at the entry. -/
def Top0 {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 0 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12

/-- The registers at the variables' arm: `Top0` at every depth of `DepthOK`. -/
def TopV {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) (s : MachineData) : Prop :=
  FrameAt (cOf t ≤ satLbr) m dd x t 0 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12

def cuts (V : Tables2) (m dd : Nat) (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .bvar => "inst_lift_go__bvar" | .miss => "inst_lift_go__miss"
    | .notapp => "inst_lift_go__notapp"
    | .appF .. => "inst_lift_go__app_f" | .appA .. => "inst_lift_go__app_a"
    | .bin .. => "inst_lift_go__bin" | .binT .. => "inst_lift_go__bin_t" | .binB .. => "inst_lift_go__bin_b"
    | .lett .. => "inst_lift_go__let" | .letT .. => "inst_lift_go__let_t" | .letV .. => "inst_lift_go__let_v"
    | .letB .. => "inst_lift_go__let_b" | .proj => "inst_lift_go__proj" | .out .. => "inst_lift_go__out"
  pre
    | .bvar => fun s => TopV m dd x t s ∧ ∃ j, x.st.viewE? (hOf t) = some (.bvar j)
    | .miss => fun s => Top0 m dd x t s ∧ s.regs.rdx.toBitVec = keyOf x t ∧
        s.regs.rcx.toBitVec = pl ∧
        s.regs.rax.toBitVec.setWidth 8 = (hdrAt x.img.us (hOf t)).setWidth 8 ∧
        ∃ v, x.st.viewE? (hOf t) = some v ∧ tagOf (.e v) ≠ 1
    | .notapp => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        s.regs.rax.toBitVec.setWidth 8 = (hdrAt x.img.us (hOf t)).setWidth 8 ∧
        ∃ v, x.st.viewE? (hOf t) = some v ∧ tagOf (.e v) ≠ 1 ∧ tagOf (.e v) ≠ 5
    | .appF f a ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        ilwE x.vs f (cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .appA f a f' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        ilwE x.vs f (cOf t) x.st = some (f', st1) ∧ s.regs.r12.toBitVec.toNat = f' ∧
        ilwE x.vs a (cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE f').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .bin ty b => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b))
    | .binT ty b ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b)) ∧
        ilwE x.vs ty (cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .binB ty b ty' st1 ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b)) ∧
        cOf t < satLbr ∧
        ilwE x.vs ty (cOf t) x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        ilwE x.vs b (cOf t + 1) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .lett ty v b => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        x.st.viewE? (hOf t) = some (.letE ty v b)
    | .letT ty v b ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ilwE x.vs ty (cOf t) x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .letV ty v b ty' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ilwE x.vs ty (cOf t) x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        ilwE x.vs v (cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .letB ty v b ty' v' st1 st2 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        cOf t < satLbr ∧
        ilwE x.vs ty (cOf t) x.st = some (ty', st1) ∧ ilwE x.vs v (cOf t) st1 = some (v', st2) ∧
        s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 ∧
        ilwE x.vs b (cOf t + 1) st2 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        Ext st1 ls.st ∧ Ext st2 ls.st ∧ (ls.st.decodeE ty').isSome ∧ (ls.st.decodeE v').isSome ∧
        ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
    | .proj => fun s => Frame m dd x t 16 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        ∃ sn i e, x.st.viewE? (hOf t) = some (.proj sn i e)
    | .out r ls => fun s => Frame m dd x t 40 s ∧
        ilw x.vs (hOf t) (cOf t) x.st = some (r, ls.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
  mem
    | .bvar | .miss => fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
    | .notapp | .bin .. | .lett .. | .proj => fun _ => SepProp.Satisfies (Mem2 dd x pl R ra t)
    | .appF _ _ ls | .appA _ _ _ _ ls | .binT _ _ ls | .binB _ _ _ _ ls | .letT _ _ _ ls | .letV _ _ _ _ _ ls
    | .letB _ _ _ _ _ _ _ ls | .out _ ls => fun _ => SepProp.Satisfies (Mem5 dd x pl R ra t ls)
  meas
    | .bvar => fun _ => 25 | .miss => fun _ => 25
    | .notapp => fun _ => 20 | .bin .. => fun _ => 18 | .lett .. => fun _ => 18 | .proj => fun _ => 18
    | .appF .. => fun _ => 10 | .appA .. => fun _ => 9
    | .binT .. => fun _ => 10 | .binB .. => fun _ => 9
    | .letT .. => fun _ => 11 | .letV .. => fun _ => 10 | .letB .. => fun _ => 9
    | .out .. => fun _ => 1

inductive FCut
  | entry
  | over

def fcuts (V : Tables2) (m dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "inst_lift_go" | .over => "inst_lift_go__over"
  pre
    | .entry => fun s => s = t ∧ t.df = false ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (instLiftGoC V m dd).args x t ∧ (instLiftGoC V m dd).acc x t ∧ StackOK dd t ∧ dd < 2 ^ 64
    | .over => fun s => Top0 m dd x t s ∧ s.regs.rdx.toBitVec = keyOf x t ∧ (∃ i, Walk.Wn.IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧
        ∃ v, x.st.viewE? (hOf t) = some v ∧ tagOf (.e v) ≠ 1
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((instLiftGoC V m dd).pre x t.noMem ∗ R))
    | .over => fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
  meas | .entry => fun _ => 2 | .over => fun _ => 1

/-! ## Facts the regions share -/

/-- A child with an exact range is cut at every depth from `satLbr` on. -/
theorem edge_cut {st : Store} {b c : Nat} (hc : satLbr ≤ c) (hb : st.lbr b < satLbr) : lbrCut st b c = true := by
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
  lia

/-- A child whose range is not known is never cut. -/
theorem edge_go {st : Store} {b c : Nat} (hb : st.lbr b = satLbr) : lbrCut st b c = false := by
  simp only [lbrCut, hb, Nat.lt_irrefl, decide_false, Bool.false_and]

/-- The test `cmpl $65535, %eax` on a range as the text loads it: not equal, so the range is exact. -/
theorem edge_ne {w : BitVec 16} {l : Nat} (hw : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = l)
    (h : (BitVec.setWidth 32 w == 65535#32) = false) : l < satLbr := by
  have h1 := w.isLt
  have h2 : (BitVec.setWidth 32 w).toNat ≠ 65535 := fun e => by
    have : BitVec.setWidth 32 w = 65535#32 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
    rw [this] at h; exact absurd h (by decide)
  simp only [BitVec.toNat_setWidth] at hw h2
  unfold satLbr
  lia

/-- The same test: equal, so the range is not known. -/
theorem edge_eq {w : BitVec 16} {l : Nat} (hw : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = l)
    (h : BitVec.setWidth 32 w = 65535#32) : l = satLbr := by
  rw [h] at hw
  rw [← hw]; rfl

/-- The contract's pre, unfolded. -/
theorem goC_pre (V : Tables2) (m dd : Nat) (x : GoArgs V) (t : MachineData) :
    (instLiftGoC V m dd).pre x t.noMem = LSCells x t (LS.ofArgs x) := rfl

end ConLecheX86.F2.Prove.F5.InstLift.Go
