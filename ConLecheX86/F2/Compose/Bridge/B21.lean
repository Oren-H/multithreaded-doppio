import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.M1.LinkIntern
import X86WP.Mech.Conseq
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Prove.F5.MkAppNTables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MkBVar2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B21
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## The laws a knot view gives the bridge -/

/-- **What a knot view gives the bvar maker's bridge.** -/
structure BvarLaws (V : ConLecheX86.F2.Prove.F7.KView) where
  /-- The bvar table's image in an image of the other tables. -/
  bv : V.T.Img → BvarImg
  /-- The other tables' cells besides the bvar table's. -/
  fr : BitVec 64 → V.T.Img → SepProp
  /-- The other tables' cells hold the bvar table's cells and the frame. -/
  cells : ∀ S tv, V.T.cells S tv ⊢ BvarCells S (bv tv) ∗ fr S tv
  /-- An image of the other tables gives the bvar table's view. -/
  ok : ∀ st img tv, V.T.ok st img tv → BvarOK st (bv tv)
  /-- And its access facts. -/
  acc : ∀ S tv, V.T.acc S tv → BvarAcc (bv tv)
  /-- **A bvar make keeps an image of the other tables**, at the same frame, in the same place and size. -/
  made : ∀ (S : BitVec 64) (st st' : Store) (img img' : StoreImg2) (tv : V.T.Img) (bv' : BvarImg) (i h : Nat),
    V.T.ok st img tv → V.T.acc S tv → StoreImgOK2 st img → st.mkBVar2 i = some (h, st') → StoreImgOK2 st' img' →
    BvarOK st' bv' → Grow2 img img' → bv'.base = (bv tv).base → Fresh02 img img' h 2 →
    ∃ tv', V.T.ok st' img' tv' ∧ V.tGeom tv tv' ∧ (BvarCells S bv' ∗ fr S tv ⊢ V.T.cells S tv')

/-! ## The model: the tier's `internBVarEF2` -/

omit [XHost] in
/-- The tier's `internF2 v` runs with the store's `intern2` answer, the state's store replaced. -/
theorem intern_runF2 {σ : Type} [IndCtx σ] {s : σ} {v : Node} {h : Handle} {st' : Store}
    (hv : (IndCtx.store s).intern2 v = some (h, st')) :
    ConLecheX86.Model.Ind.internF2 v s = .ok (h, IndCtx.setStore s st') := by
  simp [ConLecheX86.Model.Ind.internF2, getStore, setStore, hv, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

omit [XHost] in
/-- The to-form's model at the tier: `internBVarEF2 i` is the store's `mkBVar2 i` with the knot state's store
replaced (a bvar node is of a fixed kind: `internC2` is `intern2` there, `Store.internC2_fixed`). -/
theorem internBVar_run (T : ConLecheX86.F2.Prove.F11.TierI) {σ : RState} {i h : Nat} {st' : Store}
    (hmk : σ.store.mkBVar2 i = some (h, st')) :
    @internBVarEF2 RState T.I i σ = .ok (h, { σ with store := st' }) := by
  have hv : (@IndCtx.store RState T.I σ).intern2 (.e (.bvar i)) = some (h, st') := by
    rw [T.store_eq]; exact hmk
  have hr := @intern_runF2 RState T.I σ _ _ _ hv
  rw [T.setStore_eq] at hr
  exact hr

/-! ## The store step of a bvar make -/

omit [XHost] in
/-- **A bvar make is a store step**: the image grew, the one made node (at its placement) has its cache word 0, the
declaration words and the literal flags are unchanged, and the R clause holds. -/
theorem storeStep_of_mkBVar {st st' : Store} {img img' : StoreImg2} {i h : Nat} (hok : StoreImgOK2 st img)
    (hi : st.mkBVar2 i = some (h, st')) (hgr : Grow2 img img') (hf : Fresh02 img img' h 2) :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 (v := .e (.bvar i))
    ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hi)
  have hR : ConLecheX86.Prove.View.StoreStepR st st' :=
    ConLecheX86.Prove.View.storeStepR_intern2 (v := .e (.bvar i)) hok.wf trivial rfl hi
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, hR⟩
  intro g ent hg hn w hw
  rcases ConLecheX86.Link.intern2_cases (v := .e (.bvar i)) hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg] at hn; cases hn
  · rw [ConLecheX86.Link.addNode2_nodes] at hg
    split at hg
    · rename_i htg
      subst htg
      cases hg
      have hw2 : w = 2 := by
        simp [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords] at hw
        exact hw
      subst hw2
      have h1 := hok.top
      have h2 := ConLecheX86.Model.top_le_place st.top (.e (.bvar i))
      exact hf (by omega)
    · rw [hg] at hn; cases hn

omit [XHost] in
theorem live_of_mkBVar {st st' : Store} {i h : Nat} (hwf : st.WF2) (hi : st.mkBVar2 i = some (h, st')) :
    LiveE st' h ∧ st.Ext st' := by
  obtain ⟨-, hx, hn, -⟩ := ConLecheX86.Link.intern2_spec_WF2 (v := .e (.bvar i)) hwf trivial hi
  refine ⟨?_, hx⟩
  show (st'.viewE? h).isSome = true
  simp only [ConLecheX86.Link.viewE_of_node hn, Option.isSome_some]

/-! ## The frame: the knot's cells besides the maker's -/

/-- The knot's cells besides the store's and the other tables' (`KCells` without its first two parts). -/
def eRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

/-- The knot's pre is the maker's cells beside the frame. -/
theorem pre_split {V : ConLecheX86.F2.Prove.F7.KView} (L : BvarLaws V) {S B r14 r15 : BitVec 64} (h14 : r14 = S)
    (h15 : r15 = B) (x : ConLecheX86.F2.Prove.F7.KImg V) (W : SepProp) :
    ConLecheX86.F2.Prove.F7.KCells V S B x ∗ W ⊢
      (StoreCells2 r15 r14 x.img ∗ BvarCells r14 (L.bv x.tv)) ∗ (L.fr S x.tv ∗ eRest V S B x ∗ W) := by
  rw [h14, h15]
  have e : ConLecheX86.F2.Prove.F7.KCells V S B x = StoreCells2 B S x.img ∗ (V.T.cells S x.tv ∗ eRest V S B x) := rfl
  rw [e]
  refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (L.cells S x.tv)))) ?_
  simp only [sepConj_assoc]
  exact entails_refl _

/-- The maker's cells beside the frame are the knot's cells of the new image. -/
theorem post_join {V : ConLecheX86.F2.Prove.F7.KView} (L : BvarLaws V) {S B r14 r15 : BitVec 64} (h14 : r14 = S)
    (h15 : r15 = B) (x : ConLecheX86.F2.Prove.F7.KImg V) (img' : StoreImg2) (bv' : BvarImg) (tv' : V.T.Img)
    (hc : BvarCells S bv' ∗ L.fr S x.tv ⊢ V.T.cells S tv') (W : SepProp) :
    (StoreCells2 r15 r14 img' ∗ BvarCells r14 bv') ∗ (L.fr S x.tv ∗ eRest V S B x ∗ W) ⊢
      ConLecheX86.F2.Prove.F7.KCells V S B ⟨img', tv', x.env, x.kept, x.hs⟩ ∗ W := by
  rw [h14, h15]
  have e : ConLecheX86.F2.Prove.F7.KCells V S B ⟨img', tv', x.env, x.kept, x.hs⟩ =
      StoreCells2 B S img' ∗ (V.T.cells S tv' ∗ eRest V S B x) := rfl
  rw [e]
  have e2 : (StoreCells2 B S img' ∗ BvarCells S bv') ∗ (L.fr S x.tv ∗ eRest V S B x ∗ W) =
      (StoreCells2 B S img' ∗ ((BvarCells S bv' ∗ L.fr S x.tv) ∗ eRest V S B x)) ∗ W := by
    simp only [sepConj_assoc]
  rw [e2]
  exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_left hc))

/-! ## The bridge -/

theorem mkBVarK_of_mkBVarC {T : ConLecheX86.F2.Prove.F11.TierI} (L : BvarLaws T.V) {nd d : Nat} {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets d e) :
    (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hrdi, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hka, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, L.bv y.x.tv, y.a.v⟩,
    L.fr y.S y.x.tv ∗ eRest T.V y.S y.B y.x ∗
      (ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact pre_split L h14 h15 y.x _
  ·
    exact ⟨hrep.1, L.ok _ _ _ hrep.2.1, hrdi⟩
  ·
    refine ⟨?_, L.acc _ _ hka.2.1⟩
    show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
    rw [h14, h15]; exact hka.1
  ·
    intro s
    simp only [ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun bv' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmk, hso, hbo, hgr, hbase, hfr, _⟩ => ?_
    obtain ⟨tv', hto, htg, hc⟩ :=
      L.made y.S _ _ _ _ _ bv' _ _ hrep.2.1 hka.2.1 hrep.1 hmk hso hbo hgr hbase hfr
    obtain ⟨hlive, hext⟩ := live_of_mkBVar hrep.1.wf2 hmk
    have hstep := storeStep_of_mkBVar hrep.1 hmk hgr hfr
    have hrun := internBVar_run T hmk
    refine entails_trans (post_join L h14 h15 y.x img' bv' tv' hc _) ?_
    exact Entails.sepExists_right s.regs.rax.toBitVec.toNat
      (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', tv', y.x.env, y.x.kept, y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg T.V)
      (Entails.sepExists_right y.φ (SepProp.pure_intro
        ⟨hrun, ⟨rfl, hlive⟩,
          ⟨hso, hto, T.V.env_step hrep.2.2.1 hrep.1 hext hstep, T.V.h_step hrep.2.2.2.1 hext,
            (by first | exact T.V.kept_step hrep.2.2.2.2 hrep.1 hext hstep | exact T.V.kept_step hrep.2.2.2.2 hext hstep)⟩,
          ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, htg, rfl, rfl, T.V.keptGeom_refl _⟩, hext, Nat.le_refl _,
          ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hgr.old⟩))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he.1

theorem st_mk_bvar_meetsK {T : ConLecheX86.F2.Prove.F11.TierI} (L : BvarLaws T.V) {nd k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k) :
    (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") :=
  mkBVarK_of_mkBVarC L (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk)

end ConLecheX86.F2.Compose.Bridge.B21
