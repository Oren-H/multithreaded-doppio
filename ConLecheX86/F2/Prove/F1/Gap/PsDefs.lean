import ConLecheX86.F2.Prove.F1.Gap.FarArea
import ConLecheX86.F2.Prove.F1.Gap.PsInner
import ConLecheX86.F2.Prove.F1.PsLines2Mem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2}

/-- **The list with nothing in it**: its size and room as `fr_parse` wrote them, the counters 0, no slot taken. -/
structure FarFree (F : FarImg) : Prop where
  size : ∃ e, e ≤ 28 ∧ F.ws.length = 2 * 2 ^ e ∧ F.mask = BitVec.ofNat 64 (2 ^ e - 1) ∧ (F.room.toNat < 2 ^ e ∨ e = 0)
  cN : F.cN = 0#64
  cL : F.cL = 0#64
  cE : F.cE = 0#64
  free : AreaFree F.ws

/-- With the mark 0 the empty list is lawful beside any maps without a gap. -/
theorem FarFree.ok {F : FarImg} (h : FarFree F) {p : PState} {m : RenMap} {img : StoreImg2} {ids : ConLecheX86.Prove.F1.Apply.IdImg} (hg : GapOK p m img ids false) (cs : Chunks) :
    FarOK m m ids false cs F (turnFars ids) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.size
  exact farOK_begin hg cs h1 h2 h3 h4 h.cN h.cL h.cE h.free

/-- With the mark 0 the two renumberings are one and the list is empty. -/
theorem FarOK.free {m r : RenMap} {ids : ConLecheX86.Prove.F1.Apply.IdImg} {cs : Chunks} {F : FarImg} {fs : Fars} (h : FarOK m r ids false cs F fs) :
    m = r ∧ fs = turnFars ids ∧ FarFree F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := farOK_end h
  obtain ⟨e, n, e1, e2, e3, -, e5⟩ := h.size
  exact ⟨h1, (h.off rfl).2.2, ⟨e, e1, e2, e3, e5.imp (fun h => by lia) fun h => h.1⟩, h2, h3, h4, h5⟩

omit [XHost] in
theorem chunkCells_plain : ∀ cs : Chunks, X86WP.Heap.ROPlain (chunkCells cs)
  | [] => .emp
  | c :: r => .sepConj (.pointsToBytesRO _ _) (chunkCells_plain r)

omit [XHost] in
theorem farCells_noRO (S : BitVec 64) (F : FarImg) : SepProp.NoRO (FarCells S F) :=
  .sepConj (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _)
    (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.pointsTo64 _ _)))))))))
    (.pointsToWords64 _ _)

/-- The view `W` with the word `S_GAPS` = `z` and the list beside its cells, the input's pieces `cs` to read. -/
def farView (z : BitVec 32) (cs : Chunks) (W : RestView) : RestView where
  Img := W.Img × FarImg
  cells S wi := W.cells S wi.1 ∗ ((S + 3696#64) ↦₃₂ z) ∗ FarCells S wi.2
  ok p wi := W.ok p wi.1 ∧ FarFree wi.2
  acc S wi := W.acc S wi.1 ∧ wi.2.acc ∧ ConLecheX86.Prove.F1.Apply.NamAcc S
  keepE h he := ⟨W.keepE h.1 he, h.2⟩
  ro := W.ro ∗ chunkCells cs
  roPlain := .sepConj W.roPlain (chunkCells_plain cs)
  noRO S wi := .sepConj (W.noRO S wi.1) (.sepConj (.pointsTo32 _ _) (farCells_noRO S wi.2))
  keep a b := W.keep a.1 b.1 ∧ b.2.base = a.2.base ∧ b.2.ws.length = a.2.ws.length
  keep_refl wi := ⟨W.keep_refl wi.1, rfl, rfl⟩
  keep_trans h h' := ⟨W.keep_trans h.1 h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- An image over `farView z cs W` read over `W`. -/
def unGap {z : BitVec 32} {cs : Chunks} {W : RestView} (q : PImg V (farView z cs W)) : PImg V W := ⟨q.img, q.vi, q.ids, q.wi.1⟩

theorem PCells_gap {z : BitVec 32} {cs : Chunks} {W : RestView} (B S : BitVec 64) (q : PImg V (farView z cs W)) :
    PCells V (farView z cs W) B S q = (PCells V W B S (unGap q) ∗ ((S + 3696#64) ↦₃₂ z) ∗ FarCells S q.wi.2) := by
  show ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ _)) ∗ (W.cells S q.wi.1 ∗ _)) = _
  rw [← SepProp.sepConj_assoc]; rfl

/-- What the end of `ps_lines` asks of the reader's own state. -/
structure RdShape (g : Rd) : Prop where
  kn : g.kn.length = 4096
  km : g.km.length = 1024
  kl : g.kl.length = 1024
  vn : g.vn.length = 8192
  vm : g.vm.length = 2048
  vl : g.vl.length = 2048
  msk : g.mn.length = 4096 ∧ g.ml.length = 1024
  bare : g.lim = 0#64 → RdClean g

omit [XHost] in
/-- A line's rest stands in the input's pieces as the line does. -/
theorem LineIn.drop {cs : Chunks} {base : BitVec 64} {L : List (BitVec 8)} {o : Nat} (h : LineIn cs base L) (ho : o ≤ L.length) :
    LineIn cs (base + BitVec.ofNat 64 o) (L.drop o) := fun j n hj => by
  rw [List.length_drop] at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.drop_drop]
  exact h (o + j) n (by lia)

/-- **What holds at `ps_lines__gaps` before line `j`**: the frame, `rbx` = the line's first byte, and the lines before it applied with the renumbering by numbers: the parse state
and what stands beside its image, `pm`, with the image `q`. The mark is 1 at the way in; nothing here reads it. -/
def GapsRegs {W : RestView} (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (t : MachineData) (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W))
    (g : Rd) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) ∧
  j ≤ x.ls.length ∧ linesR (applyLineMF2 room) (x.p, x.k.m) (x.ls.take j) = .ok (pm.1, pm.2.m) ∧ POKG V (withTab W) pm.1 pm.2 q ∧
  PAccG V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q pm.2 ∧ Grow2 x.q.img q.img ∧ W.keep x.q.wi q.wi ∧ ConLecheX86.Prove.Twin.IdKeepW x.q.ids q.ids ∧ x.k.keep pm.2 ∧
  LinesAt x.ls x.L ∧ RdOK x.base x.L.length ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧ RdShape g ∧ LineIn x.k.cs x.base x.L

/-- An image and the list as one image over the view of the fast ways, and the lines of a call over it. -/
def gapImg {z : BitVec 32} {cs : Chunks} {W : RestView} (F : FarImg) (q : PImg V (withTab W)) : PImg V (withTab (farView z cs W)) := ⟨q.img, q.vi, q.ids, (q.wi, F)⟩
def gapArgs {W : RestView} (b : Bool) (x : LsArgsG V (withTab W)) : LsArgs V (withTab (farView (gapWord b) x.k.cs W)) := ⟨x.p, gapImg x.k.F x.q, x.base, x.ls, x.L⟩

/-- **The memory at `ps_lines__gaps`** relative to `rsp` = `r`: the loop's (`LoopMem`), over the view with the word `S_GAPS` and the list. -/
def GapsMem {W : RestView} (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (k : FarS) (q : PImg V (withTab W)) (g : Rd)
    (r : BitVec 64) : SepProp :=
  LoopMem dc (gapArgs k.g x) R ra t (gapImg k.F q) g r

structure Res {W : RestView} (room : Room) (x : LsArgsG V (withTab W)) (t : MachineData) (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) : Prop where
  lines : linesR (applyLineMF2 room) (x.p, x.k.m) (x.ls.take i) = .ok (pm.1, pm.2.m)
  ok : POKG V (withTab W) pm.1 pm.2 q
  acc : PAccG V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q pm.2
  grow : Grow2 x.q.img q.img
  keep : W.keep x.q.wi q.wi
  ids : ConLecheX86.Prove.Twin.IdKeepW x.q.ids q.ids
  far : x.k.keep pm.2
  le : i ≤ x.ls.length
  rest : i < x.ls.length → q.ids.xl ≤ q.ids.ne ∧ RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16
  at_ : LinesAt x.ls x.L
  rd : RdOK x.base x.L.length
  inp : LineIn x.k.cs x.base x.L
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

def HandH {W : RestView} (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (s : MachineData),
    i < x.ls.length → Res room x t i pm q → RdClean g → StackAt (dc + 80) t.regs.rsp.toBitVec → dc + 88 < 2 ^ 64 →
    s.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t s → s.df = false → Kept t s →
    s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls i) → s.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length →
    s.dmem ⊨ LoopMem dc (gapArgs pm.2.g x) R ra t (gapImg pm.2.F q) g (t.regs.rsp.toBitVec - 72#64) →
      Runs (Kraken.Labels.label! "ps_plain") s T

def GapsStatement (V : Tables2) (W : RestView) : Prop :=
  ∀ (room : Room) (dc : Nat), (withScr (pgLineN V W room)).Meets dc (Kraken.Labels.label! "pg_line") →
    ∀ (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (T : MachineState → Prop),
      (∀ st, (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t st → T st) → HandH room dc x R ra t T →
      ∀ (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (s : MachineData),
      GapsRegs room dc x t j pm q g s → Satisfies (GapsMem dc x R ra t pm.2 q g s.regs.rsp.toBitVec) s.dmem →
        Runs (Kraken.Labels.label! "ps_lines__gaps") s T

end ConLecheX86.F2.Prove.F1.Gap
