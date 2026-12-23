import ConLecheX86.F2.Prove.F1.Rn.ParseC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView (LImg LCellsC LCells LCells_def LCellsC_def LOKc LAccC LKeepC)
open ConLecheX86.Prove.Store (LitCell)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclAcc DeclsOK)
open ConLecheX86.Prove.F1.PgLine (plCode)
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.Prove.F1.Apply (IdImg IdCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB lineFcB)

namespace ConLecheX86.F2.Prove.F1.Rn

/-- The reader's cells besides the words of LREC and of the three buffers. -/
def LRest (cap : Nat) (S : BitVec 64) (wi : LImg) : SepProp :=
  ((S + 56#64) ↦₆₄ wi.c.slim) ∗ ((S + 64#64) ↦₆₄ wi.c.fuel) ∗
    ((S + BitVec.ofNat 64 760) ↦₆₄ (wi.c.LA.b + BitVec.ofNat 64 (8 * wi.c.LA.n))) ∗
    ((S + BitVec.ofNat 64 768) ↦₆₄ (wi.c.LA.b + BitVec.ofNat 64 (8 * wi.c.LA.W.length))) ∗
    ((S + BitVec.ofNat 64 784) ↦₆₄ (wi.c.IA.b + BitVec.ofNat 64 (8 * wi.c.IA.n))) ∗
    ((S + BitVec.ofNat 64 792) ↦₆₄ (wi.c.IA.b + BitVec.ofNat 64 (8 * wi.c.IA.W.length))) ∗
    ((S + BitVec.ofNat 64 808) ↦₆₄ (wi.c.RA.b + BitVec.ofNat 64 (8 * wi.c.RA.n))) ∗
    ((S + BitVec.ofNat 64 816) ↦₆₄ (wi.c.RA.b + BitVec.ofNat 64 (8 * wi.c.RA.W.length))) ∗
    ((S + 752#64) ↦₆₄ wi.c.LA.b) ∗ ((S + 776#64) ↦₆₄ wi.c.IA.b) ∗ ((S + 800#64) ↦₆₄ wi.c.RA.b) ∗
    ((S + 1616#64) ↦₆₄ wi.sbase) ∗ (wi.sbase ↦ₛ wi.sbuf) ∗ ((S + 680#64) ↦₆₄ wi.xB) ∗ ((S + 688#64) ↦₆₄ wi.xlim) ∗
    memRegion wi.xB wi.xcap ∗ LitCell S wi.lit ∗ ((S + 824#64) ↦₆₄ wi.ob) ∗
    ((S + 832#64) ↦₆₄ (wi.ob + BitVec.ofNat 64 (8 * wi.ow.length))) ∗ (wi.ob ↦₆₄* wi.ow) ∗
    ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap)

theorem LCellsC_split (cap : Nat) (S : BitVec 64) (wi : LImg) :
    LCellsC cap S wi = (RecCells S wi ∗ LRest cap S wi) := by
  rw [LCellsC_def, LCells_def, Prove.F1.Obj.ObjCells_def, Prove.F1.Obj.AreaCells_def, Prove.F1.Obj.AreaCells_def,
    Prove.F1.Obj.AreaCells_def]
  unfold RecCells LRest
  ac_rfl

/-- The rest does not change when only the words do. -/
theorem LRest_reworded {cap : Nat} {S : BitVec 64} {wi wi' : LImg} (h : Reworded wi wi') :
    LRest cap S wi' = LRest cap S wi := by
  obtain ⟨h1, -, h2, h3, h4⟩ := h
  unfold LRest
  rw [h2, h3, h4, h1]
  rfl

/-! ## The image after the renumbering -/

theorem _root_.ConLecheX86.Prove.F1.Rn.Reworded.okc {cap : Nat} {p : PState} {wi wi' : LImg} (h : Reworded wi wi') (hk : LOKc cap p wi)
    (hc : wi'.c.OK) : LOKc cap p wi' := by
  obtain ⟨h1, h0, h2, h3, h4⟩ := h
  exact ⟨by rw [h1]; exact hk.lit, h0.trans hk.lr, hc, by rw [h1]; exact hk.sbuf, hk.cap28, by rw [h1]; exact hk.xle,
    by rw [h1]; exact hk.ord, by rw [h2]; exact hk.lw32, hk.nn0, by rw [h1]; exact hk.ib0, by rw [h1]; exact hk.bb64,
    by rw [h1]; exact hk.db64, by rw [h1]; exact hk.dcap32⟩

theorem _root_.ConLecheX86.Prove.F1.Rn.Reworded.keepC {wi wi' : LImg} (h : Reworded wi wi') : LKeepCB wi wi' := by
  obtain ⟨h1, -, -, -, -⟩ := h
  rw [h1]
  exact ⟨⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

variable [XHost]

theorem _root_.ConLecheX86.Prove.F1.Rn.Reworded.accC {cap : Nat} {S : BitVec 64} {wi wi' : LImg} (h : Reworded wi wi') (ha : LAccC cap S wi) :
    LAccC cap S wi' := by
  obtain ⟨h1, -, h2, h3, h4⟩ := h
  obtain ⟨a1, ⟨b1, b2, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, b6⟩, a3, a4, a5, a6, a7⟩ := ha
  rw [← h2] at c1; rw [← h3] at d1; rw [← h4] at e1
  rw [h1]
  exact ⟨a1, ⟨b1, b2, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, b6⟩, a3, a4, a5, a6, a7⟩

/-! ## The contract over the whole image -/

section Lift
variable (V : Tables2) (cap : Nat) (pre : Array DeclH)

/-- The ghost values of a call: the parse state and its image, the line and its record, the renumbering and its
tables. -/
structure RlArgs where
  p : PState
  q : PImg V ((lineFcB cap).view pre)
  base : BitVec 64
  L : List (BitVec 8)
  pl : LinePayload
  idx : Option (IdxKey × Nat)
  m : RenMap
  T : TabImg

def rnLineCT : Contract (RlArgs V cap pre) where
  pre x t := PCells V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q ∗
    TabCells t.regs.r14.toBitVec x.T
  args x t := t.regs.rdi.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧ RecAt x.base x.L x.q.wi x.pl x.idx ∧
    plCode x.pl ≠ 23 ∧ TabsOK x.m x.T ∧ CountsAt x.m x.q.ids ∧ POK V ((lineFcB cap).view pre) x.p x.q
  post x t _ := ∃∗ wi' : LImg, ∃∗ T' : TabImg,
    ⌜RecAt x.base x.L wi' (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧ TabsOK (after x.m x.idx) T' ∧
      POK V ((lineFcB cap).view pre) x.p (withWi V x.q wi') ∧
      PAcc V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (withWi V x.q wi') ∧
      LKeepCB x.q.wi wi'⌝ ∗
    (PCells V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (withWi V x.q wi') ∗
      TabCells t.regs.r14.toBitVec T')
  ends _ t a s := GiveUpAt t a s
  acc x t := PAcc V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q ∧ TabAcc t.regs.r14.toBitVec

theorem viewCells_split (S : BitVec 64) (wi : LImg) :
    ((lineFcB cap).view pre).cells S wi = (DeclCells S wi.d ∗ (RecCells S wi ∗ LRest cap S wi)) := by
  have h : ((lineFcB cap).view pre).cells S wi = (DeclCells S wi.d ∗ LCellsC cap S wi) := rfl
  rw [h, LCellsC_split]

def PRest (B S : BitVec 64) (q : PImg V ((lineFcB cap).view pre)) (wi : LImg) : SepProp :=
  StoreCells2 B S q.img ∗ V.cells S q.vi ∗ DeclCells S wi.d ∗ LRest cap S wi

theorem PCells_split (B S : BitVec 64) (q : PImg V ((lineFcB cap).view pre)) (wi : LImg) :
    PCells V ((lineFcB cap).view pre) B S (withWi V q wi) =
      (RecCells S wi ∗ IdCells S q.ids ∗ PRest V cap pre B S q wi) := by
  have h : PCells V ((lineFcB cap).view pre) B S (withWi V q wi) =
      ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ IdCells S q.ids)) ∗ ((lineFcB cap).view pre).cells S wi) := rfl
  rw [h, viewCells_split]
  unfold PRest
  ac_rfl

theorem PRest_reworded {B S : BitVec 64} {q : PImg V ((lineFcB cap).view pre)} {wi wi' : LImg} (h : Reworded wi wi') :
    PRest V cap pre B S q wi' = PRest V cap pre B S q wi := by
  have hd : wi'.d = wi.d := by rw [h.eq]; rfl
  unfold PRest
  rw [LRest_reworded h, hd]

/-- **The contract of `rn_line` in the caller's form.** -/
theorem rn_line_lift {d : Nat} {e : Int64} (h : lineC.Meets d e) : (rnLineCT V cap pre).Meets d e := by
  refine Contract.Meets.refine h (fun x t m R hargs hacc _ => ?_)
  obtain ⟨hdi, hrec, hne, hT, hC, hok⟩ := hargs
  refine ⟨⟨x.base, x.L, x.q.wi, x.pl, x.idx, x.m, x.T, x.q.ids⟩,
    PRest V cap pre t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.q x.q.wi, ?_, ⟨hdi, hrec, hne, hT, hC⟩, ?_, fun s => ?_,
    fun _ h => h, fun _ _ h => h⟩
  · have h := PCells_split V cap pre t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.q x.q.wi
    show PCells V _ _ _ (withWi V x.q x.q.wi) ∗ _ ⊢ _
    rw [h]
    simp only [lineC]
    xent
  · obtain ⟨⟨-, -, -, -, ha⟩, hTa⟩ := hacc
    obtain ⟨a1, ⟨b1, b2, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, b6⟩, -⟩ := ha
    exact ⟨⟨a1, c1, d1, e1⟩, hTa⟩
  · simp only [rnLineCT, lineC]
    rw [sepExists_sepConj]
    refine sepExists_elim fun wi' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun T' => ?_
    rw [sepConj_assoc]
    refine SepProp.pure_elim fun hφ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hφ
    refine Entails.sepExists_right wi' (Entails.sepExists_right T' (Entails.trans ?_ (SepProp.pure_intro
      ⟨h1, h2, h3, ?_, ?_, h4.keepC⟩)))
    · rw [PCells_split, PRest_reworded V cap pre h4]
      xent
    · obtain ⟨k1, k2, k3, k4⟩ := hok
      refine ⟨k1, k2, ?_, h4.okc k4 h1.ok⟩
      have hd : wi'.d = LImg.d x.q.wi := by rw [h4.eq]; rfl
      show DeclsOK _ wi'.d
      rw [hd]; exact k3
    · obtain ⟨⟨k1, k2, k3, k4, k5⟩, -⟩ := hacc
      refine ⟨k1, k2, k3, ?_, h4.accC k5⟩
      have hd : wi'.d = LImg.d x.q.wi := by rw [h4.eq]; rfl
      show DeclAcc _ wi'.d
      rw [hd]; exact k4

end Lift

end ConLecheX86.F2.Prove.F1.Rn
