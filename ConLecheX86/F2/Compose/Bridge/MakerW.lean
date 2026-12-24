import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.Prove.Store.GenMakers
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **What a store view gives the makers' bridges.** -/
structure GenLaws (W : SView) where
  /-- The arena image an image of the view stands for. -/
  img : W.Img → StoreImg2
  /-- The T_GEN image. -/
  gen : W.Img → GenImg
  /-- The view's other cells. -/
  fr : BitVec 64 → BitVec 64 → W.Img → SepProp
  /-- The view's cells hold the store's and T_GEN's cells and the frame. -/
  cells : ∀ B S wi, W.cells B S wi ⊢ (StoreCells2 B S (img wi) ∗ GenCells S (gen wi)) ∗ fr B S wi
  /-- An image of the view gives the makers' images. -/
  ok : ∀ st wi, W.ok st wi → GenImgsOK2 st (img wi) (gen wi)
  /-- And their access facts. -/
  acc : ∀ B S wi, W.acc B S wi → StoreAcc2 B S (img wi) ∧ GenAcc (gen wi)
  made : ∀ (B S lo : BitVec 64) (st st' : Store) (wi : W.Img) (v : Node) (h : Handle) (img' : StoreImg2)
    (g' : GenImg), W.ok st wi → W.acc B S wi → W.lok wi lo → st.internC2 v = some (h, st') →
    StoreImgOK2 st' img' → GenOKx st' g' → PayloadOK2 st' img'.us → Grow2 (img wi) img' →
    g'.base = (gen wi).base → g'.lg = (gen wi).lg → inGen v = true → v.chunk2 = false → st.KidsOK v →
    (∀ w ∈ ConLecheX86.Prove.F7.cacheWords v, Fresh02 (img wi) img' h w) →
    (ConLecheX86.Model.Store.PadsOK2 st (img wi).us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) →
    ∃ wi', W.ok st' wi' ∧ W.acc B S wi' ∧ W.lok wi' lo ∧
      ((StoreCells2 B S img' ∗ GenCells S g') ∗ fr B S wi ⊢ W.cells B S wi')

variable {σ : Type} [IndCtx σ]

omit [XHost] in
/-- The tier's `intern v` runs with M1's answer, the state's store replaced. -/
theorem intern_runF2 {s : σ} {v : Node} {h : Handle} {st' : Store}
    (hv : (IndCtx.store s).intern2 v = some (h, st')) :
    ConLecheX86.Model.Ind.internF2 v s = .ok (h, IndCtx.setStore s st') := by
  simp [ConLecheX86.Model.Ind.internF2, getStore, setStore, hv, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

omit [XHost] in
/-- The tier's maker of a variable runs with M1's answer, the state's store replaced. -/
theorem internFVar_runF2 {s : σ} {i ty h : Handle} {st' : Store}
    (hv : (IndCtx.store s).mkFVar2 i ty = some (h, st')) :
    ConLecheX86.Model.Ind.internFVarEF2 i ty s = .ok (h, IndCtx.setStore s st') := by
  simp [ConLecheX86.Model.Ind.internFVarEF2, getStore, setStore, hv, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem lzeroWC_of_mkLZeroC {W : SView} (L : GenLaws W)
    (hss : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st) {d : Nat} {e : Int64}
    (hm : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d e) : (lzeroWC σ W).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hok, _, _, hlok, _⟩ := hargs
  obtain ⟨hwa, _⟩ := hacc
  refine ⟨⟨IndCtx.store y.s, L.img y.wi, L.gen y.wi⟩,
    L.fr t.regs.r15.toBitVec t.regs.r14.toBitVec y.wi ∗ ConLecheX86.Prove.F11.G0.StackMem y.lo t.noMem,
    ?_, L.ok _ _ hok, L.acc _ _ _ hwa, ?_, fun _ _ => trivial, fun _ _ he => he.1⟩
  · show W.cells _ _ y.wi ∗ _ ⊢ _
    rw [← sepConj_assoc]
    exact sepConj_mono_left (L.cells _ _ _)
  · intro s
    show (ConLecheX86.Prove.Store.GenMadePost2 _ _ _ _ _ _ _ ∗ _) ⊢ _
    simp only [ConLecheX86.Prove.Store.GenMadePost2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hint2, hso, hgo, hpo, hgr, hgb, hgl, hfr, hpad⟩ => ?_
    have hint := (ConLecheX86.Model.Store.internC2_fixed (v := .l .zero) rfl).trans hint2
    obtain ⟨wi', hok', hacc', hlok', hc'⟩ :=
      L.made _ _ y.lo _ _ y.wi _ _ _ _ hok hwa hlok hint hso hgo hpo hgr hgb hgl rfl rfl trivial
        (fun w hw => hfr w (by rw [show freshW (.l .zero) = [2] from rfl]; exact hw))
        (ConLecheX86.Model.Store.PadsOK2.intern2_ok (L.ok _ _ hok).1 hint2 hgr hpad)
    have hrun : ConLecheX86.Model.Ind.internF2 (.l .zero) y.s =
        .ok (s.regs.rax.toBitVec.toNat, IndCtx.setStore y.s st') := intern_runF2 hint2
    have hok'' : W.ok (IndCtx.store (IndCtx.setStore y.s st')) wi' := by rw [hss]; exact hok'
    intro hp hh
    rw [← sepConj_assoc] at hh
    exact sepExists_intro (IndCtx.setStore y.s st') hp (sepExists_intro wi' hp
      (pure_intro ⟨hrun, hok'', hacc', hlok'⟩ hp (sepConj_mono_left hc' hp hh)))

theorem wFnC_of_genMade {W : SView} (L : GenLaws W)
    (hss : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    {β : Type} {c : Contract β} (need : σ → MachineData → Prop) (v : MachineData → Node)
    (made : σ → MachineData → Option (Handle × Store)) (f : MachineData → AM σ Handle)
    (hmade : ∀ s t r, made s t = some r → (IndCtx.store s).intern2 (v t) = some r)
    (hrunf : ∀ s t h st', made s t = some (h, st') → f t s = .ok (h, IndCtx.setStore s st'))
    (fw : MachineData → List Nat) (mk : σ → StoreImg2 → GenImg → MachineData → β)
    (hpre : ∀ s img g t, StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ GenCells t.regs.r14.toBitVec g ⊢
      c.pre (mk s img g t) t)
    (hargs : ∀ s img g t, GenImgsOK2 (IndCtx.store s) img g → (IndCtx.store s).WF2 → need s t →
      c.args (mk s img g t) t)
    (hacc : ∀ s img g t, StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img → GenAcc g →
      c.acc (mk s img g t) t)
    (hpost : ∀ s img g t s', c.post (mk s img g t) t s' ⊢
      ConLecheX86.Prove.Store.GenMadePost2 (made s t) img g (fw t)
        s'.regs.rax.toBitVec.toNat t s')
    (hends : ∀ x t a s', c.ends x t a s' → ConLecheX86.Prove.Exit.GiveUpAt t a s')
    (hgen : ∀ t, inGen (v t) = true) (hfix : ∀ t, (v t).chunk2 = false)
    (hkids : ∀ s t, (IndCtx.store s).WF2 → need s t → (IndCtx.store s).KidsOK (v t)) (hfw : ∀ t, ∀ w ∈ ConLecheX86.Prove.F7.cacheWords (v t), w ∈ fw t)
    {d : Nat} {e : Int64} (hm : c.Meets d e) :
    (wFnC σ W need f).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs' hacc' _
  obtain ⟨hok, hwf, hneed, hlok, _⟩ := hargs'
  obtain ⟨hwa, _⟩ := hacc'
  obtain ⟨hsa, hga⟩ := L.acc _ _ _ hwa
  refine ⟨mk y.s (L.img y.wi) (L.gen y.wi) t.noMem,
    L.fr t.regs.r15.toBitVec t.regs.r14.toBitVec y.wi ∗ ConLecheX86.Prove.F11.G0.StackMem y.lo t.noMem,
    ?_, hargs _ _ _ _ (L.ok _ _ hok) hwf hneed, hacc _ _ _ _ hsa hga, ?_, fun _ _ => trivial,
    fun _ _ he => hends _ _ _ _ he⟩
  · show W.cells _ _ y.wi ∗ _ ⊢ _
    rw [← sepConj_assoc]
    exact sepConj_mono_left fun h hh => sepConj_mono_left (hpre _ _ _ _) h (L.cells _ _ _ h hh)
  · intro s
    suffices key : (ConLecheX86.Prove.Store.GenMadePost2 (made y.s t.noMem) (L.img y.wi)
        (L.gen y.wi) (fw t.noMem) s.regs.rax.toBitVec.toNat t.noMem s ∗
        (L.fr t.regs.r15.toBitVec t.regs.r14.toBitVec y.wi ∗ ConLecheX86.Prove.F11.G0.StackMem y.lo t.noMem)) ⊢
        (wFnC σ W need f).post y t.noMem s by
      exact fun hp hh => key hp (sepConj_mono_left (hpost _ _ _ _ s) hp hh)
    simp only [ConLecheX86.Prove.Store.GenMadePost2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmd, hso, hgo, hpo, hgr, hgb, hgl, hfr, hpad⟩ => ?_
    have hint2 := hmade _ _ _ hmd
    have hint := (ConLecheX86.Model.Store.internC2_fixed (hfix t.noMem)).trans hint2
    obtain ⟨wi', hok', hacc'', hlok', hc'⟩ :=
      L.made _ _ y.lo _ _ y.wi _ _ _ _ hok hwa hlok hint hso hgo hpo hgr hgb hgl (hgen _) (hfix _)
        (hkids _ _ hwf hneed) (fun w hw => hfr w (hfw _ w hw))
        (ConLecheX86.Model.Store.PadsOK2.intern2_ok (L.ok _ _ hok).1 hint2 hgr hpad)
    have hrun := hrunf _ _ _ _ hmd
    have hok'' : W.ok (IndCtx.store (IndCtx.setStore y.s st')) wi' := by rw [hss]; exact hok'
    intro hp hh
    rw [← sepConj_assoc] at hh
    exact sepExists_intro (IndCtx.setStore y.s st') hp (sepExists_intro wi' hp
      (pure_intro ⟨hrun, hok'', hacc'', hlok'⟩ hp (sepConj_mono_left hc' hp hh)))

/-- `wFnC_of_genMade` where the make is `intern (v t)` itself. -/
theorem wFnC_of_genMaker {W : SView} (L : GenLaws W)
    (hss : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    {β : Type} {c : Contract β} (need : σ → MachineData → Prop) (v : MachineData → Node)
    (fw : MachineData → List Nat) (mk : σ → StoreImg2 → GenImg → MachineData → β)
    (hpre : ∀ s img g t, StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ GenCells t.regs.r14.toBitVec g ⊢
      c.pre (mk s img g t) t)
    (hargs : ∀ s img g t, GenImgsOK2 (IndCtx.store s) img g → (IndCtx.store s).WF2 → need s t →
      c.args (mk s img g t) t)
    (hacc : ∀ s img g t, StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img → GenAcc g →
      c.acc (mk s img g t) t)
    (hpost : ∀ s img g t s', c.post (mk s img g t) t s' ⊢
      ConLecheX86.Prove.Store.GenMadePost2 ((IndCtx.store s).intern2 (v t)) img g (fw t)
        s'.regs.rax.toBitVec.toNat t s')
    (hends : ∀ x t a s', c.ends x t a s' → ConLecheX86.Prove.Exit.GiveUpAt t a s')
    (hgen : ∀ t, inGen (v t) = true) (hfix : ∀ t, (v t).chunk2 = false)
    (hkids : ∀ s t, (IndCtx.store s).WF2 → need s t → (IndCtx.store s).KidsOK (v t)) (hfw : ∀ t, ∀ w ∈ ConLecheX86.Prove.F7.cacheWords (v t), w ∈ fw t)
    {d : Nat} {e : Int64} (hm : c.Meets d e) :
    (wFnC σ W need (fun t => ConLecheX86.Model.Ind.internF2 (v t))).Meets d e :=
  wFnC_of_genMade L hss need v (fun s t => (IndCtx.store s).intern2 (v t))
    (fun t => ConLecheX86.Model.Ind.internF2 (v t)) (fun _ _ _ h => h) (fun _ _ _ _ h => intern_runF2 h) fw mk hpre hargs
    hacc hpost hends hgen hfix hkids hfw hm

end ConLecheX86.F2.Compose.Bridge

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
