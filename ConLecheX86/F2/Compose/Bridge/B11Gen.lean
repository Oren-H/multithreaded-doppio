import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.PadKeep2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.Compose.Bridge.B11Gen

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any pre_shuffle post_shuffle)

namespace ConLecheX86.F2.Compose.Bridge.B11

def GenMake (st : Store) (v : Node) (h : Handle) (st' : Store) : Prop :=
  st.intern2 v = some (h, st') ∨ st.internP2 v = some (h, st')

/-- `internC2` is a make of either kind (a level list found: `intern2`'s find). -/
theorem GenMake.of_internC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    GenMake st v h st' := by
  rcases Store.internC2_cases hi with ⟨hh, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨hm, -⟩
  · left; unfold Store.intern2; rw [hh]
  · rw [Store.hitSt_eq]; split
    · left; unfold Store.intern2; rw [hh]
    · right; exact Store.internP2_hit hh
  · left; rw [Store.internC2_miss hm] at hi; exact hi

variable [XHost]

/-- **The T_GEN part of a tables view**, second form. -/
structure GenPart (V : Tables2) where
  /-- T_GEN's image inside an image of the view. -/
  gen : V.Img → GenImg
  /-- The view's other cells. -/
  fr : BitVec 64 → V.Img → SepProp
  cells : ∀ S i, V.cells S i ⊢ GenCells S (gen i) ∗ fr S i
  ok : ∀ {st img i}, V.ok st img i → GenOKx st (gen i) ∧ PayloadOK2 st img.us
  acc : ∀ {S i}, V.acc S i → GenAcc (gen i)
  /-- The image with T_GEN replaced. -/
  upd : V.Img → GenImg → V.Img
  upd_cells : ∀ S i g, GenCells S g ∗ fr S i ⊢ V.cells S (upd i g)
  made : ∀ {st st' : Store} {img img' : StoreImg2} {i : V.Img} {v : Node} {h : Handle} {g' : GenImg},
    V.ok st img i → StoreImgOK2 st img → inGen v = true → GenMake st v h st' → StoreImgOK2 st' img' →
    GenOKx st' g' → PayloadOK2 st' img'.us → Grow2 img img' → g'.base = (gen i).base → g'.lg = (gen i).lg →
    (Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us) →
    V.ok st' img' (upd i g')
  upd_acc : ∀ {S i g}, V.acc S i → g.base = (gen i).base → g.lg = (gen i).lg → V.acc S (upd i g)

omit [XHost] in
/-- A make of a node that is not a bvar node keeps the bvar table. -/
theorem bvarOK_of_genMake {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hm : GenMake st v h st') : BvarOK st' b := by
  rcases hm with hi | hi
  · exact hb.of_intern2 hwf hv hi
  · cases hx : st.index[v]? with
    | none => rw [Store.internP2_miss hx] at hi; exact hb.of_intern2 hwf hv hi
    | some g =>
      rw [Store.internP2_hit hx] at hi
      cases hi
      exact ⟨hb.len, fun i hi hs => hb.sound i hi hs, fun g i hg => hb.complete g i hg⟩

/-- **The T_GEN part of the whole store's tables** (`storeT2`), second form: the bvar table is the frame. -/
def genPartT : GenPart storeT2 where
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
  made {st st' img img' i v h g'} hok hso hv hmk _ hgo hpo _ _ _ _ :=
    ⟨bvarOK_of_genMake hso.wf hok.1 (fun j hj => by subst hj; simp [inGen, genFixed, genVar] at hv) hmk, hgo, hpo⟩
  upd_acc {S i g} hacc hgb hgl := by
    refine ⟨hacc.1, ?_⟩
    show WrOK g.base (8 * 2 ^ g.lg)
    rw [hgb, hgl]
    exact hacc.2

theorem mkVC_of_genMaker {V : Tables2} (G : GenPart V) {β : Type} {c : Contract β}
    {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)}
    {fw : List Nat} {E : MachineData → SepProp} {eacc : MachineData → Prop}
    (v : MachineData → Node) (mk : Store → StoreImg2 → GenImg → MachineData → β)
    (pad : Store → StoreImg2 → MachineData → MachineData → Nat)
    (hmodel : ∀ st t h st', model st t = some (h, st') → GenMake st (v t) h st')
    (hgen : ∀ t, inGen (v t) = true)
    (hpre : ∀ st img g t, (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗
      GenCells t.regs.r14.toBitVec g) ∗ E t ⊢ c.pre (mk st img g t) t)
    (hargs : ∀ st img g t, GenImgsOK2 st img g → need st img t → c.args (mk st img g t) t)
    (hacc : ∀ st img g t, StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img → GenAcc g → eacc t →
      c.acc (mk st img g t) t)
    (hpost : ∀ st img g t s, c.post (mk st img g t) t s ⊢
      GenMadePost2 (model st t) img g fw (pad st img t s) t s ∗ E t)
    (hends : ∀ x t a s, c.ends x t a s → MakerEnds t a s)
    (hpz : ∀ st img (t s : MachineData) st' img', StoreImgOK2 st img →
      model st t = some (s.regs.rax.toBitVec.toNat, st') → Grow2 img img' → Pad02 img img' (pad st img t s) →
      Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us)
    {d : Nat} {e : Int64} (hm : c.Meets d e) :
    (mkVC2 V need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs' hacc' _
  obtain ⟨hso, hvok, hneed⟩ := hargs'
  obtain ⟨hsa, hva, hea⟩ := hacc'
  obtain ⟨hgo, hpo⟩ := G.ok hvok
  refine ⟨mk y.st y.img (G.gen y.vi) t.noMem, G.fr t.noMem.regs.r14.toBitVec y.vi, ?_,
    hargs _ _ _ _ ⟨hso, hgo, hpo⟩ hneed, hacc _ _ _ _ hsa (G.acc hva) hea, ?_, fun _ _ => trivial, ?_⟩
  · show StoreCells2 _ _ y.img ∗ V.cells _ y.vi ∗ E t.noMem ⊢ _
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (G.cells _ y.vi))) ?_
    rw [pre_shuffle]
    exact sepConj_mono_left (hpre _ _ _ _)
  · intro s
    refine entails_trans (sepConj_mono_left (hpost _ _ _ _ s)) ?_
    dsimp only [mkVC2]
    simp only [GenMadePost2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hint, hso', hgo', hpo', hgr, hgb, hgl, hfr, hpad⟩ => ?_
    refine entails_trans ?_ (sepExists_intro st')
    refine entails_trans ?_ (sepExists_intro img')
    refine entails_trans ?_ (sepExists_intro (G.upd y.vi g'))
    refine entails_trans ?_ (pure_intro ⟨hint, hso',
      G.made hvok hso (hgen _) (hmodel _ _ _ _ hint) hso' hgo' hpo' hgr hgb hgl (hpz _ _ _ _ _ _ hso hint hgr hpad),
      G.upd_acc hva hgb hgl, hgr, hfr,
      hpz _ _ _ _ _ _ hso hint hgr hpad⟩)
    refine sepConj_mono_right ?_
    rw [post_shuffle]
    exact sepConj_mono_left (G.upd_cells _ _ _)
  · intro a s he
    obtain ⟨⟨_, h14, h15, hdf, hk⟩, ha, hsp⟩ := hends _ _ _ _ he
    exact ⟨ha, hsp, h14, h15, hdf, hk⟩

omit [XHost] in
/-- `hpz` of `mkVC_of_genMaker` for a FIXED maker: every result of the model is `intern2` of the node and the pad is
the returned handle (`PadsOK2.intern2_ok`). -/
theorem padsZero_fixed {model : Store → MachineData → Option (Handle × Store)} {v : MachineData → Node}
    (hm2 : ∀ st t h st', model st t = some (h, st') → st.intern2 (v t) = some (h, st')) :
    ∀ st img (t s : MachineData) st' img', StoreImgOK2 st img →
      model st t = some (s.regs.rax.toBitVec.toNat, st') → Grow2 img img' →
      Pad02 img img' s.regs.rax.toBitVec.toNat → Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us :=
  fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok (hm2 _ _ _ _ hm) hg hp

end ConLecheX86.F2.Compose.Bridge.B11
