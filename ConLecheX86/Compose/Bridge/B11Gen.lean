import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.Prove.Store.FixMakers
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge.B11

variable [XHost]

/-- **The T_GEN part of a tables view.** -/
structure GenPart (V : Tables) where
  /-- T_GEN's image inside an image of the view. -/
  gen : V.Img → GenImg
  /-- The view's other cells. -/
  fr : BitVec 64 → V.Img → SepProp
  cells : ∀ S i, V.cells S i ⊢ GenCells S (gen i) ∗ fr S i
  ok : ∀ {st img i}, V.ok st img i → GenOK st (gen i) ∧ PayloadOK st img.ws
  acc : ∀ {S i}, V.acc S i → GenAcc (gen i)
  /-- The image with T_GEN replaced. -/
  upd : V.Img → GenImg → V.Img
  upd_cells : ∀ S i g, GenCells S g ∗ fr S i ⊢ V.cells S (upd i g)
  made : ∀ {st st' : Store} {img img' : StoreImg} {i : V.Img} {v : Node} {h : Handle} {g' : GenImg},
    V.ok st img i → StoreImgOK st img → inGen v = true → st.intern v = some (h, st') → StoreImgOK st' img' →
    GenOK st' g' → PayloadOK st' img'.ws → Grow img img' → g'.base = (gen i).base → g'.lg = (gen i).lg →
    V.ok st' img' (upd i g')
  upd_acc : ∀ {S i g}, V.acc S i → g.base = (gen i).base → g.lg = (gen i).lg → V.acc S (upd i g)

/-- **The T_GEN part of the whole store's tables** (`storeT`: the bvar table and T_GEN): the bvar table is the
frame; a T_GEN node is not a bvar node, so the bvar table's view is kept (`BvarOK.of_intern`). -/
def genPartT : GenPart storeT where
  gen i := i.gen
  fr S i := BvarCells S i.bv
  cells S i := by
    show BvarCells S i.bv ∗ GenCells S i.gen ⊢ GenCells S i.gen ∗ BvarCells S i.bv
    rw [sepConj_comm]
    exact entails_refl _
  ok h := ⟨h.2.1, h.2.2⟩
  acc h := h.2
  upd i g := { i with gen := g }
  upd_cells S i g := by
    show GenCells S g ∗ BvarCells S i.bv ⊢ BvarCells S i.bv ∗ GenCells S g
    rw [sepConj_comm]
    exact entails_refl _
  made {st st' img img' i v h g'} hok hso hv hint _ hgo hpo _ _ _ :=
    ⟨hok.1.of_intern hso.wf (fun j hj => by subst hj; simp [inGen, genFixed, genVar] at hv) hint, hgo, hpo⟩
  upd_acc {S i g} hacc hgb hgl := by
    refine ⟨hacc.1, ?_⟩
    show WrOK g.base (8 * 2 ^ g.lg)
    rw [hgb, hgl]
    exact hacc.2

/-- **Any reservation**: a contract met with reservation `0` is met with every reservation `d`. -/
theorem meets_any {α : Type} {c : Contract α} {e : Int64} (h : c.Meets 0 e) (d : Nat) : c.Meets d e := by
  by_cases hd : d < 2 ^ 64
  · exact h.mono_room (Nat.zero_le d) hd
  · exact Contract.Meets.of_large (by omega) e

omit [XHost] in
/-- The pre's cells reordered: the store's cells, T_GEN's cells and the extra cells first, the frame last. -/
theorem pre_shuffle (P Q F E : SepProp) : (P ∗ ((Q ∗ F) ∗ E)) = (((P ∗ Q) ∗ E) ∗ F) := by
  rw [sepConj_assoc Q F E, sepConj_comm F E, ← sepConj_assoc Q E F, ← sepConj_assoc P (Q ∗ E) F,
    ← sepConj_assoc P Q E]

omit [XHost] in
/-- The post's cells reordered: T_GEN's new cells beside the frame, the extra cells last. -/
theorem post_shuffle (Q E F : SepProp) : (Q ∗ (E ∗ F)) = ((Q ∗ F) ∗ E) := by
  rw [sepConj_comm E F, ← sepConj_assoc]

theorem mkVC_of_genMaker {V : Tables} (G : GenPart V) {β : Type} {c : Contract β}
    {need : Store → StoreImg → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)}
    {fw : List Nat} {E : MachineData → SepProp} {eacc : MachineData → Prop}
    (v : MachineData → Node) (mk : Store → StoreImg → GenImg → MachineData → β)
    (hmodel : ∀ st t, model st t = st.intern (v t)) (hgen : ∀ t, inGen (v t) = true)
    (hpre : ∀ st img g t, (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗
      GenCells t.regs.r14.toBitVec g) ∗ E t ⊢ c.pre (mk st img g t) t)
    (hargs : ∀ st img g t, GenImgsOK st img g → need st img t → c.args (mk st img g t) t)
    (hacc : ∀ st img g t, StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img → GenAcc g → eacc t →
      c.acc (mk st img g t) t)
    (hpost : ∀ st img g t s, c.post (mk st img g t) t s ⊢ GenMadePost (st.intern (v t)) img g fw t s ∗ E t)
    (hends : ∀ x t a s, c.ends x t a s → MakerEnds t a s)
    {d : Nat} {e : Int64} (hm : c.Meets d e) :
    (mkVC V need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs' hacc' _
  obtain ⟨hso, hvok, hneed⟩ := hargs'
  obtain ⟨hsa, hva, hea⟩ := hacc'
  obtain ⟨hgo, hpo⟩ := G.ok hvok
  refine ⟨mk y.st y.img (G.gen y.vi) t.noMem, G.fr t.noMem.regs.r14.toBitVec y.vi, ?_,
    hargs _ _ _ _ ⟨hso, hgo, hpo⟩ hneed, hacc _ _ _ _ hsa (G.acc hva) hea, ?_, fun _ _ => trivial, ?_⟩
  · show StoreCells _ _ y.img ∗ V.cells _ y.vi ∗ E t.noMem ⊢ _
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (G.cells _ y.vi))) ?_
    rw [pre_shuffle]
    exact sepConj_mono_left (hpre _ _ _ _)
  · intro s
    refine entails_trans (sepConj_mono_left (hpost _ _ _ _ s)) ?_
    dsimp only [mkVC]
    simp only [GenMadePost, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hint, hso', hgo', hpo', hgr, hgb, hgl, hfr⟩ => ?_
    refine entails_trans ?_ (sepExists_intro st')
    refine entails_trans ?_ (sepExists_intro img')
    refine entails_trans ?_ (sepExists_intro (G.upd y.vi g'))
    refine entails_trans ?_ (pure_intro ⟨(hmodel _ _).trans hint, hso',
      G.made hvok hso (hgen _) hint hso' hgo' hpo' hgr hgb hgl, G.upd_acc hva hgb hgl, hgr, hfr⟩)
    refine sepConj_mono_right ?_
    rw [post_shuffle]
    exact sepConj_mono_left (G.upd_cells _ _ _)
  · intro a s he
    obtain ⟨⟨_, h14, h15, hdf, hk⟩, ha, hsp⟩ := hends _ _ _ _ he
    exact ⟨ha, hsp, h14, h15, hdf, hk⟩

end ConLecheX86.Compose.Bridge.B11
