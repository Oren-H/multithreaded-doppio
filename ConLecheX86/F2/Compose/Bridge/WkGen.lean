import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Bridge.MakerW
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Store.BvarView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **The T_GEN part of a knot view's other tables.** -/
structure TGen (V : KView) where
  gen : V.T.Img → GenImg
  fr : BitVec 64 → V.T.Img → SepProp
  cells : ∀ S i, V.T.cells S i ⊢ GenCells S (gen i) ∗ fr S i
  ok : ∀ {st img i}, V.T.ok st img i → GenOKx st (gen i)
  acc : ∀ {S i}, V.T.acc S i → GenAcc (gen i)
  /-- The image with T_GEN replaced. -/
  upd : V.T.Img → GenImg → V.T.Img
  upd_cells : ∀ S i g, GenCells S g ∗ fr S i ⊢ V.T.cells S (upd i g)
  made : ∀ {st st' : Store} {img img' : StoreImg2} {i : V.T.Img} {v : Node} {h : Handle} {g' : GenImg},
    V.T.ok st img i → StoreImgOK2 st img → inGen v = true → v.chunk2 = false → st.internC2 v = some (h, st') →
    StoreImgOK2 st' img' →
    GenOKx st' g' → PayloadOK2 st' img'.us → Grow2 img img' →
    (ConLecheX86.Model.Store.PadsOK2 st img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) → V.T.ok st' img' (upd i g')
  upd_acc : ∀ {S i g}, V.T.acc S i → g.base = (gen i).base → g.lg = (gen i).lg → V.T.acc S (upd i g)
  upd_geom : ∀ {i g}, g.base = (gen i).base → g.lg = (gen i).lg → V.tGeom i (upd i g)

/-! ## A make is a knot store step -/

omit [XHost] in
/-- **A make is a `StoreStep`**: M1's `intern` adds at most the node at the old top, keeps the declaration words;
the made node's cache words are `0` in the new image. -/
theorem storeStep_of_intern {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hfix : v.chunk2 = false) (hk : st.KidsOK v) (hint : st.internC2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.Prove.F7.cacheWords v, Fresh02 img img' h w) (hgr : Grow2 img img') :
    StoreStep2 st st' img img' := by
  have hint2 : st.intern2 v = some (h, st') := (ConLecheX86.Model.Store.internC2_fixed hfix).symm.trans hint
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 hint2
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2,
    ConLecheX86.F2.Prove.View.storeStepR_intern hok.wf hk hint2⟩
  intro g ent hg hn w hw
  have hw' : w ∈ ConLecheX86.Prove.F7.cacheWords ent.node := by
    unfold cacheWords2 at hw; split at hw
    · simp at hw
    · exact hw
  rcases ConLecheX86.Link.intern2_cases hint2 with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg
    split at hg
    · rename_i htop
      subst htop
      cases hg
      exact hf w hw' (by rw [hok.top]; exact top_le_place st.top v)
    · rw [hg] at hn; exact absurd hn (by simp)

omit [XHost] in
/-- A make grows the store. -/
theorem ext_of_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hfix : v.chunk2 = false)
    (hint : st.internC2 v = some (h, st')) : st.Ext st' := by
  have hint2 : st.intern2 v = some (h, st') := (ConLecheX86.Model.Store.internC2_fixed hfix).symm.trans hint
  rcases ConLecheX86.Link.intern2_cases hint2 with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Link.addNode2_ext hwf v

/-! ## The four laws at `Wk` -/

section Laws

variable (T : TierI) (G : TGen T.V) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64)
  (nw : Nat)

/-- The frame of `Wk`'s cells besides the store's and T_GEN's. -/
def wkFr (B S : BitVec 64) (wi : WkImg T.V) : SepProp :=
  (G.fr S wi.x.tv ∗ T.V.envCells S B wi.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) wi.x.hs ∗
    T.V.keptCells S B wi.x.kept) ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ false

theorem wk_cells_gen (B S : BitVec 64) (wi : WkImg T.V) :
    (Wk T fe σ0 x0 φ0 lim nw).cells B S wi ⊢
      (StoreCells2 B S wi.x.img ∗ GenCells S (G.gen wi.x.tv)) ∗ wkFr T G lim B S wi := by
  rw [wk_cells]
  unfold KCells wkFr
  refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (G.cells S wi.x.tv)))) ?_
  xentU

theorem wk_ok_gen (st : Store) (wi : WkImg T.V) (h : (Wk T fe σ0 x0 φ0 lim nw).ok st wi) :
    GenImgsOK2 st wi.x.img (G.gen wi.x.tv) :=
  ⟨h.1.1, G.ok h.1.2.1, T.V.payload h.1.2.1⟩

theorem wk_acc_gen (B S : BitVec 64) (wi : WkImg T.V) (h : (Wk T fe σ0 x0 φ0 lim nw).acc B S wi) :
    StoreAcc2 B S wi.x.img ∧ GenAcc (G.gen wi.x.tv) :=
  ⟨h.1, G.acc h.2.1⟩

/-- **A make keeps an image of `Wk`**, at the same frame: the knot image with the store image and T_GEN replaced. -/
theorem wk_made (B S lo : BitVec 64) (st st' : Store) (wi : WkImg T.V) (v : Node) (h : Handle) (img' : StoreImg2)
    (g' : GenImg) (hok : (Wk T fe σ0 x0 φ0 lim nw).ok st wi) (hwa : (Wk T fe σ0 x0 φ0 lim nw).acc B S wi)
    (hlok : (Wk T fe σ0 x0 φ0 lim nw).lok wi lo) (hint : st.internC2 v = some (h, st'))
    (hso : StoreImgOK2 st' img') (hgo : GenOKx st' g') (hpo : PayloadOK2 st' img'.us) (hgr : Grow2 wi.x.img img')
    (hgb : g'.base = (G.gen wi.x.tv).base) (hgl : g'.lg = (G.gen wi.x.tv).lg)
    (hv : inGen v = true) (hfix : v.chunk2 = false) (hk : st.KidsOK v)
    (hf : ∀ w ∈ ConLecheX86.Prove.F7.cacheWords v, Fresh02 wi.x.img img' h w)
    (hpz : ConLecheX86.Model.Store.PadsOK2 st wi.x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    ∃ wi', (Wk T fe σ0 x0 φ0 lim nw).ok st' wi' ∧ (Wk T fe σ0 x0 φ0 lim nw).acc B S wi' ∧
      (Wk T fe σ0 x0 φ0 lim nw).lok wi' lo ∧
      ((StoreCells2 B S img' ∗ GenCells S g') ∗ wkFr T G lim B S wi ⊢ (Wk T fe σ0 x0 φ0 lim nw).cells B S wi') := by
  obtain ⟨⟨hso0, htok, henv, hh, hkept⟩, hx0, ⟨hgeo, htg, hhs, hkg⟩, hφ, hpk0⟩ := hok
  obtain ⟨hsa, hta, hea, hra, hka⟩ := hwa
  have hext : st.Ext st' := ext_of_intern hso0.wf hfix hint
  have hstep : StoreStep2 st st' wi.x.img img' := storeStep_of_intern hso0 hfix hk hint hf hgr
  refine ⟨⟨{ wi.x with img := img', tv := G.upd wi.x.tv g' }, wi.φ⟩, ⟨⟨hso, G.made htok hso0 hv hfix hint hso hgo hpo hgr hpz,
    T.V.env_step henv hso0 hext hstep, T.V.h_step hh hext,
    (by first | exact T.V.kept_step (σ := { σ0 with store := st }) hkept hso0 hext hstep
              | exact T.V.kept_step (σ := { σ0 with store := st }) hkept hext hstep)⟩, Store.Ext.trans hx0 hext,
    ⟨⟨hgr.len.trans hgeo.1, Nat.le_trans hgeo.2.1 hgr.top, ?_⟩, T.V.tGeom_trans htg (G.upd_geom hgb hgl), hhs,
      hkg⟩, hφ,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hx0 hext hpk0 (ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso0.top hgr.old)⟩, ⟨StoreAcc2.of_grow hsa hgr, G.upd_acc hta hgb hgl, hea, hra, hka⟩, hlok, ?_⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hgr.tabs
    obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, v1, v2⟩ := hgeo.2.2
    exact ⟨⟨t1.trans u1, t2.trans u2, t3.trans u3, t4.trans u4, t5.trans u5, t6.trans u6⟩, hgr.keep.1.trans v1, hgr.keep.2.trans v2⟩
  · rw [wk_cells]
    unfold KCells wkFr
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left
      (G.upd_cells S wi.x.tv g'))))
    xentU

/-- **`GenLaws` at the knot's store view**, for every tier whose knot view's other tables have a T_GEN part. -/
def genLaws_wk : GenLaws (Wk T fe σ0 x0 φ0 lim nw) where
  img wi := wi.x.img
  gen wi := G.gen wi.x.tv
  fr := wkFr T G lim
  cells := wk_cells_gen T G fe σ0 x0 φ0 lim nw
  ok := wk_ok_gen T G fe σ0 x0 φ0 lim nw
  acc := wk_acc_gen T G fe σ0 x0 φ0 lim nw
  made B S lo st st' wi v h img' g' hok hwa hlok hint hso hgo hpo hgr hgb hgl hv hfix hk hf hpz :=
    wk_made T G fe σ0 x0 φ0 lim nw B S lo st st' wi v h img' g' hok hwa hlok hint hso hgo hpo hgr hgb hgl hv hfix hk hf
      hpz

end Laws

/-! ## The T_GEN part of the whole view -/

end ConLecheX86.F2.Compose.Bridge

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
