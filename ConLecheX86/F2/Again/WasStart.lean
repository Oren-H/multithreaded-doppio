import ConLecheX86.F2.Again.Wider
import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW VW)
open ConLecheX86.F2.Compose.FrPostM (OFM)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Compose.Bridge.KeptNum

namespace ConLecheX86.F2.Again

def withMark (c : NumSt) (mk : BitVec 64) : NumSt := { c with wk := { c.wk with mark := mk } }

theorem mark_out (S : BitVec 64) (c : NumSt) : ∃ Z : SepProp, ∀ mk, NumCells S (withMark c mk) = ((S + 96#64) ↦₆₄ mk) ∗ Z := by
  refine ⟨((S + 3640#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.num) ∗ ((S + 3644#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
    ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* c.wn) ∗
    (((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 3904#64) ↦₃₂ c.wk.ser) ∗ ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept) ∗
      ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.wk.nodes)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗ ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)), fun mk => ?_⟩
  unfold NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints withMark
  dsimp only
  generalize (S + 3640#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.num = A1
  generalize (S + 3644#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.old = A2
  generalize (S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep = A3
  generalize (S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* c.wn = A4
  generalize (S + 3896#64) ↦₃₂ c.wk.tree = A5
  generalize (S + 3900#64) ↦₃₂ c.wk.turn = A6
  generalize (S + 96#64) ↦₆₄ mk = A7
  generalize (S + 3904#64) ↦₃₂ c.wk.ser = A8
  generalize (S + 3908#64) ↦₃₂ c.wk.ents = A9
  generalize (S + 3936#64) ↦₆₄ c.wk.acct = A13
  generalize (S + 3944#64) ↦₆₄ c.wk.took = A14
  generalize (S + 3912#64) ↦₃₂ c.wk.kept = A15
  generalize (S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.wk.nodes = A10
  generalize (S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront) = A11
  generalize (S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront) = A12
  ac_rfl

theorem withMark_ok {c : NumSt} (h : NumOK c) (mk : BitVec 64) : NumOK (withMark c mk) := { h with wk := h.wk.setMark mk }

def HasPiece (A c : SepProp) : Prop := ∃ Z, A = c ∗ Z

theorem HasPiece.self (c : SepProp) : HasPiece c c := ⟨emp, (sepConj_emp c).symm⟩

theorem HasPiece.left {A c : SepProp} (B : SepProp) (h : HasPiece A c) : HasPiece (A ∗ B) c := by
  obtain ⟨Z, rfl⟩ := h; exact ⟨Z ∗ B, sepConj_assoc _ _ _⟩

theorem HasPiece.right {B c : SepProp} (A : SepProp) (h : HasPiece B c) : HasPiece (A ∗ B) c := by
  obtain ⟨Z, rfl⟩ := h; exact ⟨A ∗ Z, sepConj_left_comm _ _ _⟩

theorem others_spent (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : HasPiece (others M S k) (ConLecheX86.F2.Prove.Ctx.placeSpent S) := by
  unfold others ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest ConLecheX86.F2.Prove.Kept.MemoTable.tblRest ConLecheX86.F2.Prove.Kept.MemoTable.frCells ConLecheX86.Hand.Kept.FrCtx.cells ConLecheX86.Hand.Kept.FrCtx.tabCells ConLecheX86.Hand.Kept.FrCtx.placeCells
    ConLecheX86.F2.Prove.Ctx.PlaceCells
  exact .right _ (.left _ (.right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.left _ (.right _ (.left _ (.right _ (.right _ (.left _
    (.right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.self _)))))))))))))))))))))

section View

variable [XHost] {L2 : ConLecheX86.Model.Lim2} {M : LMap} {Lw : Nat}

def wasG (g : DG (OFM (L2 := L2) M Lw)) (mk : BitVec 64) : DG (OFM (L2 := L2) M Lw) :=
  { g with w := { g.w with kept := setNum g.w.kept (withMark (numOf g.w.kept) mk) (withMark_ok (numOK g.w.kept) mk) } }

theorem pureW_was {S B : BitVec 64} {σ : St L2} {g : DG (OFM (L2 := L2) M Lw)} (h : PureW (OFM (L2 := L2) M Lw) M S B σ g) (mk : BitVec 64) : PureW (OFM (L2 := L2) M Lw) M S B σ (wasG g mk) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hacc, h6⟩ := h
  refine ⟨⟨h1, h2, h3, h4, keptOK_setNum h5 _ _⟩, fun ha => ?_, h6⟩
  obtain ⟨a1, a2, a3, a4⟩ := hacc ha
  exact ⟨a1, a2, a3, acc_setNum a4 _ _⟩

theorem viewLess_mark (S B : BitVec 64) (σ : St L2) (g : DG (OFM (L2 := L2) M Lw)) :
    ∃ Z : SepProp, ViewLess S B σ g = ((S + 96#64) ↦₆₄ (numOf g.w.kept).wk.mark) ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ Z) ∧ ∀ mk, ViewLess S B σ (wasG g mk) = ((S + 96#64) ↦₆₄ mk) ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ Z) := by
  obtain ⟨Z, hZ⟩ := mark_out S (numOf g.w.kept)
  obtain ⟨Zo, ho⟩ := others_spent M S g.w.kept
  refine ⟨Z ∗ Zo ∗ ((S + 1256#64) ↦₆₄ (g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et))) ∗ BvarCells S g.w.tv.bv ∗ ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    OuterLess S B σ g.o ∗ ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g.o.2⌝, ?_, fun mk => ?_⟩
  · have e : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept = others M S g.w.kept ∗ (((S + 96#64) ↦₆₄ (numOf g.w.kept).wk.mark) ∗ Z) :=
      (cells_numOf M S B g.w.kept).trans (congrArg (fun A => others M S g.w.kept ∗ A) (hZ (numOf g.w.kept).wk.mark))
    unfold ViewLess
    rw [e, ho]
    generalize OuterLess S B σ g.o = A4
    generalize ConLecheX86.F2.Prove.Ctx.placeSpent S = A5
    generalize (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g.o.2⌝ : SepProp) = A7
    ac_rfl
  · have e : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (wasG g mk).w.kept = others M S g.w.kept ∗ (((S + 96#64) ↦₆₄ mk) ∗ Z) :=
      (cells_setNum M S B g.w.kept _ _).trans (congrArg (fun A => others M S g.w.kept ∗ A) (hZ mk))
    unfold ViewLess
    rw [e, ho]
    show ((S + 1256#64) ↦₆₄ (g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et))) ∗ BvarCells S g.w.tv.bv ∗ ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ ((ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ Zo) ∗ (((S + 96#64) ↦₆₄ mk) ∗ Z)) ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
      OuterLess S B σ g.o ∗ ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g.o.2⌝ = _
    generalize OuterLess S B σ g.o = A4
    generalize ConLecheX86.F2.Prove.Ctx.placeSpent S = A5
    generalize (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g.o.2⌝ : SepProp) = A7
    ac_rfl

end View

section Start

variable [XHost]

omit [XHost] in
theorem ac_mark (V W m c Z D : SepProp) : V ∗ ((W ∗ (m ∗ (c ∗ Z))) ∗ D) = m ∗ (c ∗ (Z ∗ ((V ∗ W) ∗ D))) := by ac_rfl

omit [XHost] in
theorem ac_pure (p m c y : SepProp) : p ∗ (m ∗ (c ∗ y)) = m ∗ (c ∗ (p ∗ y)) := by ac_rfl

theorem start_was {x : CallArgs} {q : FrontGhost (MMi x).I}
    (hq : ConLecheX86.Prove.F9.ClCheckCap.frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q) (hE : ERec2 x q.g0) :
    ∃ (mk : BitVec 64) (Z : SepProp), frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) = ((Wof x + 96#64) ↦₆₄ mk) ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ Z) ∧
      ∀ mk', ((Wof x + 96#64) ↦₆₄ mk') ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ Z) ⊢ StartAt x := by
  obtain ⟨Z, h1, h2⟩ := viewLess_mark (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q)
  let P : Prop := PureW (OFM (L2 := (mapAtOf x).M.lim2 x.b.size) (mapAtOf x).M (mapAtOf x).Lw) (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q)
  let D : SepProp := ConLecheX86.Prove.F1.Decl.DeclCells (Wof x) q.d ∗ ConLecheX86.Prove.F9.Decl.OrderCells (Wof x) q.ob q.os ∗
    memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64).toNat - (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x).toNat) ∗
    ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)
  let W : SepProp := sevenOf (Wof x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 ∗ WideLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2
  have e1 : frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) = ⌜P⌝ ∗ (((Wof x + 96#64) ↦₆₄ (numOf (gOf q).w.kept).wk.mark) ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ (Z ∗ (W ∗ D)))) := by
    rw [body_out]
    unfold BodyLess
    rw [h1]
    exact congrArg (fun A => (⌜P⌝ : SepProp) ∗ A) (ac_mark _ _ _ _ Z D)
  have hw := fun mk' => frontPure_again hq (g := wasG (gOf q) mk') (fun _ _ => rfl) rfl
  have hE' : ∀ mk', ERec2 x (withG q (wasG (gOf q) mk')).g0 := fun mk' => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hE
    exact ⟨⟨fun hL => ⟨(h1 hL).1, (h1 hL).2⟩, h2⟩, h3⟩
  have e2 : ∀ mk', frontBody x (withG q (wasG (gOf q) mk')) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) =
      ⌜PureW (OFM (L2 := (mapAtOf x).M.lim2 x.b.size) (mapAtOf x).M (mapAtOf x).Lw) (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (wasG (gOf q) mk')⌝ ∗
        (((Wof x + 96#64) ↦₆₄ mk') ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ (Z ∗ (W ∗ D)))) := fun mk' => by
    rw [body_out]
    show ⌜_⌝ ∗ (sevenOf (Wof x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 ∗ ((WideLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 ∗
      ViewLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (wasG (gOf q) mk')) ∗ D)) = _
    rw [h2]
    exact congrArg (fun A => (⌜_⌝ : SepProp) ∗ A) (ac_mark _ _ _ _ Z D)
  refine ⟨_, ⌜P⌝ ∗ (Z ∗ (W ∗ D)), e1.trans (ac_pure _ _ _ _), fun mk' => ?_⟩
  refine entails_trans (Entails.of_eq (ac_pure _ _ _ _).symm) (entails_trans ?_ (start_of (hw mk') (hE' mk')))
  rw [e2]
  intro h hh
  rw [pure_sepConj] at hh ⊢
  exact ⟨pureW_was hh.1 mk', hh.2⟩

end Start

end ConLecheX86.F2.Again
