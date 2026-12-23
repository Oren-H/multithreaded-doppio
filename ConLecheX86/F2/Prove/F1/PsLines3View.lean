import ConLecheX86.F2.Prove.F1.PsLines2View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.Twin (pgLineCT)

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The words of the reader's loop: 152 bytes, arbitrary between two calls. -/
def RdLoop (S : BitVec 64) : SepProp := memRegion (S + 2425088#64) 152

theorem RdLoop_noRO (S : BitVec 64) : SepProp.NoRO (RdLoop S) := .memRegion _ _

/-- The access to those bytes. -/
def RdLoopAcc [XHost] (S : BitVec 64) : Prop := WrOK (S + 2425088#64) 152

/-- **The reader's whole own memory**: the tables and the loop's words. -/
def RdMem (S : BitVec 64) : SepProp := RdTab S ∗ RdLoop S

/-- The access to it. -/
def RdMemAcc [XHost] (S : BitVec 64) : Prop := RdTabAcc S ∧ RdLoopAcc S

variable [XHost] {V : Tables2}

/-- The view `W` with the loop's words beside its cells. -/
def withLoop (W : RestView) : RestView where
  Img := W.Img
  cells S wi := W.cells S wi ∗ RdLoop S
  ok := W.ok
  acc S wi := W.acc S wi ∧ RdLoopAcc S
  keepE := W.keepE
  ro := W.ro
  roPlain := W.roPlain
  noRO S wi := .sepConj (W.noRO S wi) (RdLoop_noRO S)
  keep := W.keep
  keep_refl := W.keep_refl
  keep_trans := W.keep_trans

/-- An image over `withLoop W` read over `W`. -/
def unLoop {W : RestView} (q : PImg V (withLoop W)) : PImg V W := ⟨q.img, q.vi, q.ids, q.wi⟩

/-- An image over `W` read over `withLoop W`. -/
def onLoop {W : RestView} (q : PImg V W) : PImg V (withLoop W) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem PCells_withLoop {W : RestView} (B S : BitVec 64) (q : PImg V (withLoop W)) :
    PCells V (withLoop W) B S q = (PCells V W B S (unLoop q) ∗ RdLoop S) := by
  show ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ _)) ∗ (W.cells S q.wi ∗ RdLoop S)) = _
  rw [← SepProp.sepConj_assoc]; rfl

/-- The cells over both: the caller's cells and the reader's whole memory. -/
theorem PCells_withMem {W : RestView} (B S : BitVec 64) (q : PImg V (withTab (withLoop W))) :
    PCells V (withTab (withLoop W)) B S q = (PCells V W B S (unLoop (toW q)) ∗ RdMem S) := by
  rw [PCells_withTab, PCells_withLoop, RdMem, sepConj_assoc, sepConj_comm (RdLoop S)]

/-- **`pg_line` over the view with the loop's words.** -/
theorem pgLineCT_withLoop {W : RestView} {room : Room} {d : Nat} {entry : Int64} (h : (pgLineCT V W room).Meets d entry) :
    (pgLineCT V (withLoop W) room).Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hacc
  refine ⟨⟨y.p, unLoop y.q, y.base, y.L, y.first⟩, RdLoop t.regs.r14.toBitVec, ?_, ⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4, g5⟩, ?_,
    fun s hs => hs, fun a s hs => hs⟩
  · show (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCells V (withLoop W) _ _ y.q ⊢ _
    rw [PCells_withLoop]
    show _ ⊢ ((y.base ↦ᵣ y.L) ∗ W.ro ∗ PCells V W _ _ (unLoop y.q)) ∗ RdLoop _
    simp only [SepProp.sepConj_assoc]
    exact Entails.refl _
  · intro s
    simp only [pgLineCT, sepExists_sepConj, SepProp.sepConj_assoc]
    refine sepExists_elim fun p' => sepExists_elim fun q' => ?_
    refine pure_elim fun hp => ?_
    obtain ⟨k1, k2, ⟨m1, m2, m3, m4⟩, k4, k5, k6⟩ := hp
    have hent : (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∗ RdLoop t.regs.r14.toBitVec ⊢
        (y.base ↦ᵣ y.L) ∗ (withLoop W).ro ∗ PCells V (withLoop W) t.regs.r15.toBitVec t.regs.r14.toBitVec (onLoop q') := by
      rw [PCells_withLoop]; exact entails_refl _
    exact fun hh hx => ⟨p', onLoop q', pure_intro ⟨k1, k2, ⟨m1, m2, m3, m4, g6⟩, k4, k5, k6⟩ hh (hent hh hx)⟩

end ConLecheX86.F2.Prove.F1.PsLines2
