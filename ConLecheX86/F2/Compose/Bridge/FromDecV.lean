import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.PadsLit
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.F1.PaNatVal
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Nat.NatEntries
import ConLecheX86.Prove.F1.PaNatVal
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.B11
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.B11

variable [XHost]

/-- **The limb space of a tables view** whose T_GEN part is `G`: inside `G`'s frame. -/
structure LimbPartT (V : Tables2) (G : GenPart V) where
  /-- The limb space's base (at the front's view: `limbW S`). -/
  base : BitVec 64 → V.Img → BitVec 64
  /-- The limb words. -/
  lsp : V.Img → List (BitVec 64)
  /-- The view's cells besides T_GEN and the limb space. -/
  rest : BitVec 64 → V.Img → SepProp
  cells : ∀ S i, G.fr S i ⊢ ConLecheX86.Prove.Nat.Node.LimbCells S (base S i) (lsp i) ∗ rest S i
  ok : ∀ {st img i}, V.ok st img i → (lsp i).length < 2 ^ 53
  acc : ∀ {st img S i}, V.ok st img i → V.acc S i → WrOK (base S i) (8 * (lsp i).length)
  /-- The image with T_GEN and the limb words replaced. -/
  upd : V.Img → GenImg → List (BitVec 64) → V.Img
  upd_cells : ∀ S i g l, GenCells S g ∗ (ConLecheX86.Prove.Nat.Node.LimbCells S (base S i) l ∗ rest S i) ⊢
    V.cells S (upd i g l)
  /-- A make of a T_GEN node keeps the view, T_GEN and the limb words (same count) replaced. -/
  made : ∀ {st st' : Store} {img img' : StoreImg2} {i : V.Img} {v : Node} {h : Handle} {g' : GenImg}
    {l : List (BitVec 64)},
    V.ok st img i → StoreImgOK2 st img → inGen v = true → GenMake st v h st' → StoreImgOK2 st' img' →
    GenOKx st' g' → PayloadOK2 st' img'.us → Grow2 img img' → g'.base = (G.gen i).base → g'.lg = (G.gen i).lg →
    l.length = (lsp i).length → (Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us) → V.ok st' img' (upd i g' l)
  upd_acc : ∀ {st img S i g} {l : List (BitVec 64)}, V.ok st img i → V.acc S i → g.base = (G.gen i).base →
    g.lg = (G.gen i).lg → l.length = (lsp i).length → V.acc S (upd i g l)

omit [XHost] in
/-- The native's post opened: the made node's facts, the limb words' count. -/
theorem post_open {α β γ δ : Type} {P : α → β → γ → Prop} {A : α → β → γ → SepProp} {Q : δ → Prop}
    {Lm : δ → SepProp} {Lc bu F G : SepProp}
    (h : ∀ a b c d, P a b c → Q d → A a b c ∗ (Lm d ∗ (Lc ∗ (bu ∗ F))) ⊢ G) :
    (((((∃∗ a, ∃∗ b, ∃∗ c, ⌜P a b c⌝ ∗ A a b c) ∗ Lc) ∗ (∃∗ d, ⌜Q d⌝ ∗ Lm d)) ∗ bu) ∗ F) ⊢ G := by
  rw [show (((((∃∗ a, ∃∗ b, ∃∗ c, ⌜P a b c⌝ ∗ A a b c) ∗ Lc) ∗ (∃∗ d, ⌜Q d⌝ ∗ Lm d)) ∗ bu) ∗ F) =
      ((∃∗ d, ⌜Q d⌝ ∗ Lm d) ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜P a b c⌝ ∗ A a b c) ∗ (Lc ∗ (bu ∗ F)))) by ac_rfl]
  rw [sepExists_sepConj]
  refine sepExists_elim fun d => ?_
  rw [sepConj_assoc]
  refine pure_elim fun hq => ?_
  rw [show (Lm d ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜P a b c⌝ ∗ A a b c) ∗ (Lc ∗ (bu ∗ F)))) =
      ((∃∗ a, ∃∗ b, ∃∗ c, ⌜P a b c⌝ ∗ A a b c) ∗ (Lm d ∗ (Lc ∗ (bu ∗ F)))) by ac_rfl]
  rw [sepExists_sepConj]
  refine sepExists_elim fun a => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun b => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun c => ?_
  rw [sepConj_assoc]
  exact pure_elim fun hp => h a b c d hp hq

theorem fromDecVC_of_native {V : Tables2} (G : GenPart V) (Lp : LimbPartT V G) {e : Int64}
    {d0 : Nat} (h : ConLecheX86.F2.Prove.Nat.Node.fromDecC.Meets d0 e) {d : Nat} (hd : d0 ≤ d) (lr : BitVec 64)
    (ds : List UInt8) :
    (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC V lr ds).Meets d e := by
  have hm : ConLecheX86.F2.Prove.Nat.Node.fromDecC.Meets d e := by
    by_cases hd64 : d < 2 ^ 64
    · exact h.mono_room hd hd64
    · exact Contract.Meets.of_large (by omega) e
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, hvok, hlr, hdig, hsi⟩ := hargs
  obtain ⟨hsa, hva, hrd⟩ := hacc
  obtain ⟨hgo, hpo⟩ := G.ok hvok
  refine ⟨⟨y.st, y.img, G.gen y.vi, lr, Lp.base t.noMem.regs.r14.toBitVec y.vi, Lp.lsp y.vi, ds⟩,
    Lp.rest t.noMem.regs.r14.toBitVec y.vi, ?_, ⟨⟨hso, hgo, hpo⟩, hlr, hdig, hsi, Lp.ok hvok⟩,
    ⟨hsa, G.acc hva, Lp.acc hvok hva, hrd⟩, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show StoreCells2 _ _ y.img ∗ V.cells _ y.vi ∗ _ ⊢ _
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (G.cells _ y.vi))) ?_
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (Lp.cells _ y.vi)))) ?_
    simp only [ConLecheX86.F2.Prove.Nat.Node.fromDecC, ConLecheX86.F2.Prove.Nat.Node.EntryCells]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  ·
    intro s
    simp only [ConLecheX86.F2.Prove.Nat.Node.fromDecC, ConLecheX86.F2.Prove.Nat.Node.MadePost, GenMadePost2]
    refine post_open fun st' img' g' l hP hQ => ?_
    obtain ⟨hint, hso', hgo', hpo', hgr, hgb, hgl, hfr, hpad⟩ := hP
    have hpz := padsOK_natLit hso hint hgr hpad
    refine Entails.sepExists_right st' (Entails.sepExists_right img'
      (Entails.sepExists_right (Lp.upd y.vi g' l) ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hint, hso',
      Lp.made hvok hso (gen_inGen_of_natLit _) (GenMake.of_internC2 hint) hso' hgo' hpo' hgr hgb hgl hQ hpz,
      Lp.upd_acc hvok hva hgb hgl hQ, hgr, hfr 2 (List.mem_singleton.2 rfl), hpz⟩)
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (Lp.upd_cells _ _ _ _)))
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Compose.Bridge.B11
