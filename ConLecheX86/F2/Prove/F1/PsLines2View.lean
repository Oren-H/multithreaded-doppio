import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.PsView
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.Twin (pgLineCT psLinesCT)

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The reader's own memory between two calls: the keys of the tables of number texts (4,096), of name ids (1,024) and of level lists
(1,024) are 0 but for the first of each, which the entry writes anew (a call on few lines leaves 1 there); their values, the names' images,
the saved words and the list buffer are arbitrary. -/
def RdTab (S : BitVec 64) : SepProp :=
  memRegion (S + 2097152#64) 8 ∗ ((S + 2097160#64) ↦₆₄* List.replicate 4095 0#64) ∗ memRegion (S + 2129920#64) 32768 ∗
    memRegion (S + 2162688#64) 8 ∗ ((S + 2162696#64) ↦₆₄* List.replicate 1023 0#64) ∗ memRegion (S + 2195456#64) 8192 ∗
    memRegion (S + 2359296#64) 8 ∗ ((S + 2359304#64) ↦₆₄* List.replicate 1023 0#64) ∗ memRegion (S + 2392064#64) 8192 ∗
    memRegion (S + 2424832#64) 192

theorem RdTab_noRO (S : BitVec 64) : SepProp.NoRO (RdTab S) :=
  .sepConj (.memRegion _ _) (.sepConj (.pointsToWords64 _ _) (.sepConj (.memRegion _ _)
    (.sepConj (.memRegion _ _) (.sepConj (.pointsToWords64 _ _) (.sepConj (.memRegion _ _)
      (.sepConj (.memRegion _ _) (.sepConj (.pointsToWords64 _ _) (.sepConj (.memRegion _ _) (.memRegion _ _)))))))))

/-- The access to that memory: one window of the work region. -/
def RdTabAcc [XHost] (S : BitVec 64) : Prop := WrOK (S + 2097152#64) 327872

variable [XHost] {V : Tables2}

/-- The view `W` with the reader's own memory beside its cells. -/
def withTab (W : RestView) : RestView where
  Img := W.Img
  cells S wi := W.cells S wi ∗ RdTab S
  ok := W.ok
  acc S wi := W.acc S wi ∧ RdTabAcc S
  keepE := W.keepE
  ro := W.ro
  roPlain := W.roPlain
  noRO S wi := .sepConj (W.noRO S wi) (RdTab_noRO S)
  keep := W.keep
  keep_refl := W.keep_refl
  keep_trans := W.keep_trans

/-- An image over `withTab W` read over `W`. -/
def toW {W : RestView} (q : PImg V (withTab W)) : PImg V W := ⟨q.img, q.vi, q.ids, q.wi⟩

/-- An image over `W` read over `withTab W`. -/
def ofW {W : RestView} (q : PImg V W) : PImg V (withTab W) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem PCells_withTab {W : RestView} (B S : BitVec 64) (q : PImg V (withTab W)) :
    PCells V (withTab W) B S q = (PCells V W B S (toW q) ∗ RdTab S) := by
  show ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ _)) ∗ (W.cells S q.wi ∗ RdTab S)) = _
  rw [← SepProp.sepConj_assoc]; rfl

/-- **`pg_line` over the larger view.** -/
theorem pgLineCT_withTab {W : RestView} {room : Room} {d : Nat} {entry : Int64} (h : (pgLineCT V W room).Meets d entry) :
    (pgLineCT V (withTab W) room).Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hacc
  refine ⟨⟨y.p, toW y.q, y.base, y.L, y.first⟩, RdTab t.regs.r14.toBitVec, ?_, ⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4, g5⟩, ?_,
    fun s hs => hs, fun a s hs => hs⟩
  · show (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCells V (withTab W) _ _ y.q ⊢ _
    rw [PCells_withTab]
    show _ ⊢ ((y.base ↦ᵣ y.L) ∗ W.ro ∗ PCells V W _ _ (toW y.q)) ∗ RdTab _
    simp only [SepProp.sepConj_assoc]
    exact Entails.refl _
  · intro s
    simp only [pgLineCT, sepExists_sepConj, SepProp.sepConj_assoc]
    refine sepExists_elim fun p' => sepExists_elim fun q' => ?_
    refine pure_elim fun hp => ?_
    obtain ⟨k1, k2, ⟨m1, m2, m3, m4⟩, k4, k5, k6⟩ := hp
    have hent : (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∗ RdTab t.regs.r14.toBitVec ⊢
        (y.base ↦ᵣ y.L) ∗ (withTab W).ro ∗ PCells V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec (ofW q') := by
      rw [PCells_withTab]; exact entails_refl _
    exact fun hh hx => ⟨p', ofW q', pure_intro ⟨k1, k2, ⟨m1, m2, m3, m4, g6⟩, k4, k5, k6⟩ hh (hent hh hx)⟩

end ConLecheX86.F2.Prove.F1.PsLines2
