import ConLecheX86.F2.Prove.F1.PsLines2Code
import ConLecheX86.F2.Prove.F1.PsLines2View
import ConLecheX86.F2.Prove.F1.PsLines2State
import ConLecheX86.F2.Prove.F1.PsLines2Tab
import ConLecheX86.F2.Prove.F1.MaskNames
import ConLecheX86.Prove.F1.PsLinesCuts
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)
open ConLeche.Frontend (ExprRec)
open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView}

/-- The ghost of the reader's own state between two lines. -/
structure Rd where
  fn : BitVec 64
  ie : BitVec 64
  off : BitVec 32
  w20 : BitVec 32
  cnt : BitVec 64
  kn : List (BitVec 64)
  vn : List (BitVec 32)
  km : List (BitVec 64)
  vm : List (BitVec 32)
  kl : List (BitVec 64)
  vl : List (BitVec 32)
  nimg : BitVec 64
  pimg : BitVec 64
  noff : BitVec 32
  last : BitVec 32
  pnam : BitVec 32
  lim : BitVec 64
  macc : BitVec 32
  mn : List (BitVec 32)
  ml : List (BitVec 32)

/-- The names' images as `ps_lines__gen` takes them: with no image kept for the last name, nothing is known (`ps_lines__gen_new`), so a line
may come there with an image half learnt. -/
def gNorm (g : Rd) : Rd :=
  if g.pimg = 0#64 then { g with nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } else g

/-- The handle the map of expressions (names) holds at an id. -/
abbrev exAt (m : IdImg) (i : Nat) : BitVec 32 := m.ex.cells.getD i 0#32
abbrev nmAt (m : IdImg) (i : Nat) : BitVec 32 := m.nm.cells.getD i 0#32

/-- What the table of level lists says: at a parse state and a table of the level names, of a text, its handle, its length and its mask. -/
abbrev LGT := PState → NTab → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → Prop

/-- What the table of number texts says: the text of an expression's id with its handle, and a mask that covers the level names of that expression. -/
def NumMk (p : PState) (m : IdImg) (t : BitVec 64) (v n k : BitVec 32) : Prop :=
  NumGood p.exprs.size (exAt m) t v n ∧ Covers m.tab k (NamesOf p.st v.toNat)

/-- What the reader's own state says at a parse state, but for the next expression id: `LG` is what the table of level lists says of a
text. -/
structure RdSt (LG : LGT) (p : PState) (m : IdImg) (g : Rd) : Prop where
  name : NameSt p.names.size g.nimg g.pimg g.noff
  /-- The handle kept for the last name's id, whenever an image of that id is kept. -/
  pnam : g.pimg ≠ 0#64 → 0 < p.names.size ∧ g.pnam = nmAt m (p.names.size - 1)
  num : MTab (NumMk p m) 12 g.kn g.vn g.mn
  nam : Tab (NumGood p.names.size (nmAt m)) 10 g.km g.vm
  lst : MTab (LG p m.tab) 10 g.kl g.vl g.ml
  lim : g.lim = 0#64 ∨ g.lim = 8#64
  /-- With the limit 0 nothing was put into a table: the keys are those of the entry. -/
  bare : g.lim = 0#64 → g.kn = (List.replicate 4096 0#64).set 0 1#64 ∧ g.km = (List.replicate 1024 0#64).set 0 1#64 ∧
    g.kl = (List.replicate 1024 0#64).set 0 1#64

/-- `LG` stays true over a line; the table of the level names may have grown. -/
def LGKeep (LG : LGT) : Prop :=
  ∀ {room : Room} {p p' : PState} {l : List UInt8}, ConLecheX86.Link.Parse.Grow.Inv p → lineStep room p l = .ok p' →
    ∀ {T T' : NTab}, T.Le T' → ∀ t v n k, LG p T t v n k → LG p' T' t v n k

def MkCells (S : BitVec 64) (macc : BitVec 32) (mn ml : List (BitVec 32)) : SepProp :=
  ((S + 4032#64) ↦₃₂ macc) ∗ memRegion (S + 4040#64) 8 ∗ (X86WP.Heap.pointsToWords32 (S + 3112960#64) mn) ∗ (X86WP.Heap.pointsToWords32 (S + 3129344#64) ml)

example : True := by have := @MkCells.eq_1; trivial

/-- The reader's own memory in the loop: the ghost's values at their places. -/
def RdCells (S : BitVec 64) (g : Rd) : SepProp :=
  ((S + 2097152#64) ↦₆₄* g.kn) ∗ (X86WP.Heap.pointsToWords32 (S + 2129920#64) g.vn) ∗
    ((S + 2162688#64) ↦₆₄* g.km) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) g.vm) ∗
    ((S + 2359296#64) ↦₆₄* g.kl) ∗ (X86WP.Heap.pointsToWords32 (S + 2392064#64) g.vl) ∗
    ((S + 2424832#64) ↦₆₄ g.nimg) ∗ ((S + 2424840#64) ↦₆₄ g.pimg) ∗ ((S + 2424848#64) ↦₃₂ g.noff) ∗
    ((S + 2424852#64) ↦₃₂ g.last) ∗ ((S + 2424856#64) ↦₃₂ g.pnam) ∗ memRegion (S + 2424860#64) 28 ∗
    ((S + 2424888#64) ↦₆₄ g.lim) ∗ memRegion (S + 2424896#64) 128 ∗ MkCells S g.macc g.mn g.ml

variable [XHost]

/-- The parse state's invariant from its image. -/
theorem POK.inv {p : PState} {q : PImg V (withTab W)} (h : POK V (withTab W) p q) : ConLecheX86.Link.Parse.Grow.Inv p :=
  ⟨h.1.st.wf, h.1.nmDec, h.1.lvDec, h.1.exDec⟩

/-- The bytes of the line at the cursor, as con-leche reads them. -/
abbrev D (x : LsArgs V (withTab W)) (k : Nat) : List UInt8 := bytesU (x.L.drop (off x.ls k))

/-- The reader's three tables: number texts, name ids, level lists. -/
inductive Tb where
  | num
  | nam
  | lst

inductive Cut (V : Tables2) (W : RestView) where
  | entry
  | next (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | gen (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | app (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | lam (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | pi (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | nm (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | cst (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | made (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W))
  /-- before line `k`, behind the general reader: `N` expressions stood before that line -/
  | genn (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (N : Nat)
  /-- before line `k`, when the line before made the last expression of `p`: `r13` still holds that id's image -/
  | step (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  /-- the same with `r12` right already, when the image's last digit is a nine -/
  | carry (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  /-- all lines are read; table `w` is emptied up to its block `j`, the tables before it are empty -/
  | wipe (w : Tb) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64))

/-- What holds everywhere in line `k` between the calls: the frame (four pushes and 40 bytes: `rsp` 72 below the entry's), r14, r15, DF,
the machine constants kept, `rbp` = the text `},"ie":` with the next id's first digit, the parse state `p` after the first `k` lines with
its image `q`, the access facts, and the reader's own state `g`. -/
def LoopCore (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbp.toBitVec = g.ie ∧
  k ≤ x.ls.length ∧ linesM room x.p (x.ls.take k) = .ok p ∧ POK V (withTab W) p q ∧
  PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ W.keep x.q.wi q.wi ∧
  ConLecheX86.Prove.Twin.IdKeepW x.q.ids q.ids ∧
  LinesAt x.ls x.L ∧ RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
  StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧
  RdSt LG p q.ids g

/-- What holds at every cut of the loop, before or inside line `k`: `LoopCore`, `rbx` = line `k`'s first byte, `r11` = the last
expression's handle whenever an image of its id is kept, `r12`, `r13` = what is known of the last and of the next id's text. -/
def LoopRegs (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  LoopCore LG room dc x t k p q g s ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls k) ∧
  (s.regs.r12.toBitVec ≠ 0#64 → 0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64) ∧
  PredSt p.exprs.size s.regs.r12.toBitVec s.regs.r13.toBitVec g.off g.ie g.fn

theorem RdSt.norm {LG : LGT} {p : PState} {m : IdImg} {g : Rd} (h : RdSt LG p m g) :
    RdSt LG p m (gNorm g) := by
  unfold gNorm
  split
  · exact ⟨NameSt.reset _, fun h0 => absurd rfl h0, h.num, h.nam, h.lst, h.lim, h.bare⟩
  · exact h

/-- Every line may go to `ps_lines__gen`. -/
theorem LoopRegs.norm {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopRegs LG room dc x t k p q g s) : LoopRegs LG room dc x t k p q (gNorm g) s := by
  have e : (gNorm g).ie = g.ie ∧ (gNorm g).off = g.off ∧ (gNorm g).fn = g.fn := by unfold gNorm; split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, hb, hr, hP⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7.trans e.1.symm, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20.norm⟩, hb, hr, ?_⟩
  rw [e.1, e.2.1, e.2.2]; exact hP

/-- What holds before line `k` when the last expression's image is still in `r13`: `LoopRegs` but for the prediction. -/
def StepRegs (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (k : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  LoopCore LG room dc x t k p q g s ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls k) ∧
  (0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64) ∧
  MidSt (p.exprs.size - 1) s.regs.r13.toBitVec g.off g.ie g.fn

def LoopMem (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd)
    (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ g.fn) ∗ ((r + 8#64) ↦₆₄ g.ie) ∗ ((r + 16#64) ↦₃₂ g.off) ∗
  ((r + 20#64) ↦₃₂ g.w20) ∗ ((r + 24#64) ↦₆₄ g.cnt) ∗
  ((r + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
  memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ RdCells t.regs.r14.toBitVec g) ∗ R)

/-- Table `w`'s place behind `S`, its number of blocks of 64 bytes, and the tables behind it. -/
def wOff : Tb → Nat | .num => 2097152 | .nam => 2162688 | .lst => 2359296
def wLen : Tb → Nat | .num => 512 | .nam => 128 | .lst => 128
def wRest : Tb → Nat | .num => 2 | .nam => 1 | .lst => 0

/-- The keys while the tables are emptied. -/
def WipeKeys (w : Tb) (j : Nat) (g : Rd) (rest : List (BitVec 64)) : Prop :=
  match w with
  | .num => g.kn = List.replicate (8 * j) 0#64 ++ rest ∧ g.km.length = 1024 ∧ g.kl.length = 1024
  | .nam => g.kn = List.replicate 4096 0#64 ∧ g.km = List.replicate (8 * j) 0#64 ++ rest ∧ g.kl.length = 1024
  | .lst => g.kn = List.replicate 4096 0#64 ∧ g.km = List.replicate 1024 0#64 ∧ g.kl = List.replicate (8 * j) 0#64 ++ rest

/-- What holds while the tables are emptied: the frame and the result; the reader's state is only memory now. -/
def WipeRegs (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData) (w : Tb) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64)) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  linesM room x.p x.ls = .ok p ∧ POK V (withTab W) p q ∧
  PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ W.keep x.q.wi q.wi ∧
  ConLecheX86.Prove.Twin.IdKeepW x.q.ids q.ids ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧
  g.vn.length = 8192 ∧ g.vm.length = 2048 ∧ g.vl.length = 2048 ∧ (g.mn.length = 4096 ∧ g.ml.length = 1024) ∧
  s.regs.rax.toBitVec = 0#64 ∧ j < wLen w ∧ rest.length = 8 * (wLen w - j) ∧ WipeKeys w j g rest ∧
  s.regs.rcx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (wOff w + 64 * j) ∧
  s.regs.rdx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (wOff w + 64 * wLen w)

/-- **The line counter** (`24(%rsp)`): as long as it is positive, so many lines may still be made without a test: 64 bytes, 4 units of the
arena, one slot of T_APP and one id each, the ids below `2 ^ 28`, whose masks have a place. It falls by no more than two fifths of the bytes behind us, and by `e`, what the line under way has taken before it is known to be whole (so it
cannot wrap: the bytes are fewer than `2 ^ 64`). -/
structure CntOK (ls : List (List UInt8)) (k top limit room ne cap : Nat) (c : BitVec 64) (e : Nat := 0) : Prop where
  low : -(2 * (off ls k : Int)) - 120 - 5 * (e : Int) ≤ 5 * c.toInt
  bytes : 0 < c.toInt → (off ls k : Int) + 64 * c.toInt ≤ (enc ls).length
  arena : 0 < c.toInt → (top : Int) + 4 * c.toInt ≤ limit
  slots : 0 < c.toInt → c.toInt ≤ room
  ids : 0 < c.toInt → (ne : Int) + c.toInt ≤ cap ∧ (ne : Int) + c.toInt ≤ 268435456

theorem CntOK.zero (ls : List (List UInt8)) (k top limit room ne cap : Nat) : CntOK ls k top limit room ne cap 0#64 := by
  have h : (0#64 : BitVec 64).toInt = 0 := by decide
  refine ⟨by rw [h]; omega, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> rw [h] at h0 <;> omega

/-- The counter at line `k` of the state `q`. -/
abbrev LoopCnt (x : LsArgs V (withTab W)) (k : Nat) (q : PImg V (withTab W)) (g : Rd) (e : Nat := 0) : Prop :=
  CntOK x.ls k q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne (min q.ids.cap q.ids.xl) g.cnt e

/-- The first bytes by which the loop's head tells the kinds of a line apart. -/
abbrev appHead : List UInt8 := [0x7B, 0x22, 0x61, 0x70, 0x70, 0x22, 0x3A, 0x7B]
abbrev lamHead : List UInt8 := [0x7B, 0x22, 0x69, 0x65]
abbrev piHead : List UInt8 := [0x7B, 0x22, 0x66, 0x6F, 0x72, 0x61, 0x6C, 0x6C]
abbrev nmHead : List UInt8 := [0x7B, 0x22, 0x69, 0x6E]
abbrev cstHead : List UInt8 := [0x7B, 0x22, 0x63, 0x6F, 0x6E, 0x73, 0x74, 0x22]

structure MadeOK (room : Room) (x : LsArgs V (withTab W)) (S : BitVec 64) (k : Nat) (p : PState) (q : PImg V (withTab W)) (e : ExprRec) (h : Handle)
    (p' : PState) (q' : PImg V (withTab W)) : Prop where
  lt : k < x.ls.length
  step : ∀ hk : k < x.ls.length, lineStep room p x.ls[k] = exprEntryF2 p p.exprs.size e
  entry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size e = .ok p'
  exprs : p'.exprs = p.exprs.push h
  names : p'.names = p.names
  levels : p'.levels = p.levels
  img : StoreImgOK2 p'.st q'.img
  vok : V.ok p'.st q'.img q'.vi
  vacc : V.acc S q'.vi
  dec : (p'.st.decodeE h).isSome
  ids : q'.ids = q.ids
  wi : q'.wi = q.wi
  grow : Grow2 q.img q'.img

/-- The cut table of `ps_lines`, at the twin contract over `withTab W`. -/
def cuts (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (Cut V W) where
  lab
    | .entry => "ps_lines"
    | .next .. => "ps_lines__next"
    | .gen .. => "ps_lines__gen"
    | .app .. => "ps_lines__app"
    | .lam .. => "ps_lines__lam"
    | .pi .. => "ps_lines__pi"
    | .nm .. => "ps_lines__nm"
    | .cst .. => "ps_lines__cst"
    | .made .. => "ps_lines__made"
    | .genn .. => "ps_lines__gen_n"
    | .step .. => "ps_lines__step"
    | .carry .. => "ps_lines__carry"
    | .wipe .num .. => "ps_lines__wipe"
    | .wipe .nam .. => "ps_lines__wipe_namt"
    | .wipe .lst .. => "ps_lines__wipe_lstt"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).args x s ∧
        (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).acc x s ∧
        StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
    | .next k p q g => fun s => LoopRegs LG room dc x t k p q g s ∧ LoopCnt x k q g
    | .gen k p q g => fun s => LoopRegs LG room dc x t k p q (gNorm g) s ∧ k < x.ls.length
    | .app k p q g => fun s => LoopRegs LG room dc x t k p q g s ∧ k < x.ls.length ∧ (D x k).take 8 = appHead ∧ LoopCnt x k q g
    | .lam k p q g => fun s => LoopRegs LG room dc x t k p q g s ∧ k < x.ls.length ∧ (D x k).take 4 = lamHead ∧ LoopCnt x k q g
    | .pi k p q g => fun s => LoopRegs LG room dc x t k p q g s ∧ k < x.ls.length ∧ (D x k).take 8 = piHead ∧ LoopCnt x k q g
    | .nm k p q g => fun s => LoopRegs LG room dc x t k p q g s ∧ k < x.ls.length ∧ (D x k).take 4 = nmHead ∧ LoopCnt x k q g
    | .cst k p q g => fun s => LoopRegs LG room dc x t k p q g s ∧ k < x.ls.length ∧ (D x k).take 8 = cstHead ∧ LoopCnt x k q g
    | .made k p q g e h p' q' => fun s => LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t k p q g s ∧
        MadeOK room x t.regs.r14.toBitVec k p q e h p' q' ∧ Covers q.ids.tab g.macc (NamesOf p'.st h) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (k + 1)) ∧ s.regs.rax.toBitVec.toNat = h ∧
        MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn ∧
        CntOK x.ls (k + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (g.cnt - 3#64)
    | .genn k p q g N => fun s => LoopCore LG room dc x t k p q g s ∧ LoopCnt x k q g ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls k) ∧ (N ≤ p.exprs.size ∧ p.exprs.size ≤ N + 1) ∧
        (s.regs.r12.toBitVec ≠ 0#64 → 0 < N) ∧ PredSt N s.regs.r12.toBitVec s.regs.r13.toBitVec g.off g.ie g.fn ∧ g.w20 = BitVec.ofNat 32 N
    | .step k p q g => fun s => StepRegs LG room dc x t k p q g s ∧ LoopCnt x k q g
    | .carry k p q g => fun s => StepRegs LG room dc x t k p q g s ∧ LoopCnt x k q g ∧ s.regs.r12 = s.regs.r13 ∧
        s.regs.r13.toBitVec.ult 4107282860161892352#64 = false
    | .wipe w j p q g rest => fun s => WipeRegs room dc x t w j p q g rest s
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
          ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).pre x t.noMem ∗ R))
    | .next _ _ q g | .gen _ _ q g | .app _ _ q g | .lam _ _ q g | .pi _ _ q g | .nm _ _ q g | .cst _ _ q g | .made _ _ _ g _ _ _ q
    | .genn _ _ q g _ | .step _ _ q g | .carry _ _ q g | .wipe _ _ _ q g _ =>
        fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 10 * x.ls.length + 1020
    | .next k _ _ _ => fun _ => 10 * (x.ls.length - k) + 1009
    | .app k _ _ _ | .lam k _ _ _ | .pi k _ _ _ | .nm k _ _ _ | .cst k _ _ _ => fun _ => 10 * (x.ls.length - k) + 1008
    | .gen k _ _ _ => fun _ => 10 * (x.ls.length - k) + 1006
    | .made k _ _ _ _ _ _ _ => fun _ => 10 * (x.ls.length - k) + 1005
    | .genn k _ _ _ _ => fun _ => 10 * (x.ls.length - k) + 1012
    | .step k _ _ _ => fun _ => 10 * (x.ls.length - k) + 1011
    | .carry k _ _ _ => fun _ => 10 * (x.ls.length - k) + 1010
    | .wipe w j _ _ _ _ => fun _ => 150 * wRest w + (wLen w - j)

end ConLecheX86.F2.Prove.F1.PsLines2
