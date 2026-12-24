import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Compose.Supply.LvlSubstKSupply
import ConLecheX86.F2.Compose.Supply.PartIlp
import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Compose.Bridge.LrKnotWM
import ConLecheX86.F2.Compose.Bridge.LrKnotL
import ConLecheX86.F2.Flush.Below.Intern2Flags
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Prove.Walk.LrAsm
import ConLecheX86.F2.Prove.Walk.LrNtab
import ConLecheX86.F2.Prove.Walk.LrB
import ConLecheX86.F2.Prove.Walk.LrLc
import ConLecheX86.F2.Prove.Walk.LrText
import ConLecheX86.F2.Prove.Walk.LrTopView
import ConLecheX86.F2.Prove.Walk.LrTopWays
import ConLecheX86.F2.Prove.Walk.WmLv
import ConLecheX86.Hand.Prove.F5c.ILPXMeets2
import ConLecheX86.Hand.Prove.F5c.ILPXTop2
import ConLecheX86.Hand.Prove.F5c.ILPXMeets2Text
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Store.MkBVar2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (cacheWords2)
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.F2.Compose.Bridge (dwT freshT wTg genPartG)
open ConLecheX86.F2.Compose.Bridge.LrKnot (VT)
open ConLecheX86.F2.Prove.Walk.LrTop (imL imN)
open ConLecheX86.Prove.F7 (cStackSlack)

namespace ConLecheX86.F2.Compose.Supply.LrSupply

/-- The model makes one node, no name, whose cache words are among `fw`. -/
def OneNode (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat) : Prop :=
  ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st') ∧ (∀ w ∈ cacheWords2 v, w ∈ fw) ∧ ∀ p, v ≠ .n p

/-- An expression maker other than the constants'. -/
theorem oneE {st st' : Store} {v : NodeE} {h : Handle} (hnc : ∀ n us, v ≠ .const n us) (hch : (Node.e v).chunk2 = false)
    (hm : st.internE2 v = some (h, st')) : ∃ v', st.internC2 v' = some (h, st') ∧ (∀ w ∈ cacheWords2 v', w ∈ [2]) ∧ ∀ p, v' ≠ .n p := by
  refine ⟨.e v, by rw [Store.internC2_fixed hch]; exact hm, fun w hw => ?_, fun _ h => by cases h⟩
  unfold cacheWords2 at hw
  split at hw
  · cases hw
  · cases v <;> simp only [ConLecheX86.Prove.F7.cacheWords] at hw ⊢ <;> first | exact hw | exact absurd rfl (hnc _ _)

/-- A level maker. -/
theorem oneL {st st' : Store} {v : NodeL} {h : Handle} (hch : (Node.l v).chunk2 = false) (hm : st.intern2 (.l v) = some (h, st')) :
    ∃ v', st.internC2 v' = some (h, st') ∧ (∀ w ∈ cacheWords2 v', w ∈ [2]) ∧ ∀ p, v' ≠ .n p := by
  refine ⟨.l v, by rw [Store.internC2_fixed hch]; exact hm, fun w hw => ?_, fun _ h => by cases h⟩
  unfold cacheWords2 at hw
  split at hw
  · cases hw
  · exact hw

variable [XHost]

/-- **A step from one view of the other tables to a finer one** that every maker makes. -/
structure Lifts (V V' : Tables2) : Prop where
  keep : TablesKeep2 V → TablesKeep2 V'
  maker : ∀ {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    {E : MachineData → SepProp} {eacc : MachineData → Prop}, OneNode model fw →
    ∀ {d : Nat} {e : Int64}, (mkVC2 V need model fw E eacc).Meets d e → (mkVC2 V' need model fw E eacc).Meets d e

theorem Lifts.trans {V V' V'' : Tables2} (h : Lifts V V') (h' : Lifts V' V'') : Lifts V V'' :=
  ⟨fun hk => h'.keep (h.keep hk), fun hm _ _ h0 => h'.maker hm (h.maker hm h0)⟩

theorem lifts_dwT (V : Tables2) : Lifts V (dwT V) :=
  ⟨ConLecheX86.F2.Compose.Bridge.dwT_keep, fun hm _ _ h =>
    ConLecheX86.F2.Compose.Supply.PartIlp.mkVC_dwC (fun st t h st' hh => let ⟨v, h1, _, h3⟩ := hm st t h st' hh; ⟨v, h1, h3⟩) h⟩

theorem lifts_freshT (V : Tables2) (st0 : Store) : Lifts V (freshT V st0) :=
  ⟨fun hk => ConLecheX86.F2.Compose.Bridge.freshT_keep hk st0, fun hm _ _ h =>
    ConLecheX86.F2.Compose.Bridge.mkVC_fresh st0 (fun st t h st' hh => let ⟨v, h1, h2, _⟩ := hm st t h st' hh; ⟨v, h1, h2⟩) h⟩

/-- **The step to the view with the kept memo tables**: a maker leaves the tables and grows the store. -/
theorem lifts_imL (V : Tables2) (g : TblImg) (fe : EnvV) : Lifts V (imL V g fe) where
  keep := ConLecheX86.F2.Prove.Walk.LrTop.imL_keep
  maker := by
    intro need model fw E eacc hmodel d e hm
    refine Contract.Meets.refine hm ?_
    intro y t _ _ hargs hacc _
    obtain ⟨hso, hv, hneed⟩ := hargs
    refine ⟨⟨y.st, y.img, y.vi.1⟩, tblCells t.regs.r14.toBitVec y.vi.2, ?_, ⟨hso, hv.1, hneed⟩, ⟨hacc.1, hacc.2.1.1, hacc.2.2⟩, ?_, fun _ _ => trivial,
      fun _ _ he => he⟩
    · show _ ∗ ((_ ∗ _) ∗ _) ⊢ (_ ∗ _ ∗ _) ∗ _
      exact Entails.of_eq (by ac_rfl)
    · intro s
      show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img × TblImg, _
      simp only [mkVC2, sepExists_sepConj]
      refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
      obtain ⟨v, hint, _, _⟩ := hmodel _ _ _ _ hmod
      have hx : Ext y.st st' := ConLecheX86.F2.Compose.Supply.FrVMakers.ext_internC2 hso.wf hint
      have hd : st'.decl = y.st.decl := congrArg (·.1) (ConLecheX86.F2.Prove.F11.EnvKeepRead.internC2_declFlags hint)
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (vi', y.vi.2) ?_))
      refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hv.2.1.ext hso.wf hx, hv.2.2.1, hv.2.2.2.mono fun _ _ hM => hM.ext hso.wf hx hd⟩,
        ⟨hva', hacc.2.1.2⟩, hgr, hfr⟩)
      show (_ ∗ _ ∗ _) ∗ _ ⊢ _ ∗ ((_ ∗ _) ∗ _)
      exact Entails.of_eq (by ac_rfl)

/-- **The step to that view without the cells of the numbered walk's table.** -/
theorem lifts_imN (V : Tables2) (g : TblImg) (fe : EnvV) : Lifts V (imN V g fe) where
  keep := ConLecheX86.F2.Prove.Walk.LrTop.imN_keep
  maker := by
    intro need model fw E eacc hmodel d e hm
    refine Contract.Meets.refine hm ?_
    intro y t _ _ hargs hacc _
    obtain ⟨hso, hv, hneed⟩ := hargs
    refine ⟨⟨y.st, y.img, y.vi.1⟩, tblCells0 t.regs.r14.toBitVec y.vi.2, ?_, ⟨hso, hv.1, hneed⟩, ⟨hacc.1, hacc.2.1.1, hacc.2.2⟩, ?_, fun _ _ => trivial,
      fun _ _ he => he⟩
    · show _ ∗ ((_ ∗ _) ∗ _) ⊢ (_ ∗ _ ∗ _) ∗ _
      exact Entails.of_eq (by ac_rfl)
    · intro s
      show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img × TblImg, _
      simp only [mkVC2, sepExists_sepConj]
      refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
      obtain ⟨v, hint, _, _⟩ := hmodel _ _ _ _ hmod
      have hx : Ext y.st st' := ConLecheX86.F2.Compose.Supply.FrVMakers.ext_internC2 hso.wf hint
      have hd : st'.decl = y.st.decl := congrArg (·.1) (ConLecheX86.F2.Prove.F11.EnvKeepRead.internC2_declFlags hint)
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (vi', y.vi.2) ?_))
      refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hv.2.1.ext hso.wf hx, hv.2.2.1, hv.2.2.2.mono fun _ _ hM => hM.ext hso.wf hx hd⟩,
        ⟨hva', hacc.2.1.2⟩, hgr, hfr⟩)
      show (_ ∗ _ ∗ _) ∗ _ ⊢ _ ∗ ((_ ∗ _) ∗ _)
      exact Entails.of_eq (by ac_rfl)

/-- From the store's own tables to `inst_lr`'s view. -/
theorem lifts_VT (st0 : Store) (vi0 : StoreTImg) : Lifts (wTg vi0) (VT st0 vi0) := (lifts_dwT _).trans (lifts_freshT _ _)

theorem lifts_all (st0 : Store) (vi0 : StoreTImg) (g : TblImg) (fe : EnvV) : Lifts (wTg vi0) (imL (VT st0 vi0) g fe) :=
  (lifts_VT st0 vi0).trans (lifts_imL _ _ _)

/-- The same to the view of the walk. -/
theorem lifts_allN (st0 : Store) (vi0 : StoreTImg) (g : TblImg) (fe : EnvV) : Lifts (wTg vi0) (imN (VT st0 vi0) g fe) :=
  (lifts_VT st0 vi0).trans (lifts_imN _ _ _)

/-- **Where the text of every routine under `inst_lr` lies.** -/
structure Places : Prop where
  lr : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.inst_lr k
  lv : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WmLv.code k
  ilp : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.inst_lparams k
  ilpx : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.inst_lparams_x k
  subst : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst k
  app : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_app k
  far : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_app_far k
  lam : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lam k
  pi : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_pi k
  bvar : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k
  letE : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_let k
  proj : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_proj k
  sort : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_sort k
  const : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_const k
  fvar : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_fvar k
  llist : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_llist k
  lsucc : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k
  lmax : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k
  limax : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k
  genFix : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix k
  wrap : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k
  zero : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.cap_zero_side k

/-- **The walk and its entry**, at every view at which what they call meets its contract. -/
structure Walks : Prop where
  /-- `inst_rev_go_n` with its room: the makers' `m` and 14 levels of `inst_rev_go_b`, there before it looks at the stack. -/
  go : ∀ {V : Tables2} {m : Nat}, ConLecheX86.F2.Prove.Walk.CalleesM V m → ∀ dd,
    (ConLecheX86.F2.Prove.Walk.GoN.goRC V (ConLecheX86.F2.Prove.Walk.classRoom m) dd).Meets dd (Kraken.Labels.label! "inst_rev_go_n")
  /-- `inst_rev_go_b`, as `inst_lr_go_b` calls it. -/
  goB : ∀ {V : Tables2} {m : Nat}, ConLecheX86.F2.Prove.Walk.CalleesM V m → ∀ dd,
    (ConLecheX86.F2.Prove.Walk.GoN.B.goBC V m dd).Meets dd (Kraken.Labels.label! "inst_rev_go_b")
  clear : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") →
    ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear")
  range : ∀ {V : Tables2} {dm : Nat}, ConLecheX86.F2.Prove.Walk.CalleesM V dm → ∀ g dd,
    (ConLecheX86.F2.Prove.Walk.Wn.rangeShC (imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")

/-- `st_app_far` is there: what `st_mk_app`'s entries ask of the host beside their own file. -/
theorem Places.farOK (P : Places) : ConLecheX86.F2.Prove.Store.MkApp.FarOK :=
  let ⟨_, h⟩ := P.far
  ConLecheX86.F2.Prove.Store.MkApp.farOK_of_place h

/-- **What the level walk calls**, in every view that the makers step to and that holds the declaration words. -/
theorem ilpCallees_of (P : Places) {vi0 : StoreTImg} {V' : Tables2} (L : Lifts (wTg vi0) V') (hd : ∀ st img vi, V'.ok st img vi → DeclWordOK2 st img.us) :
    ConLecheX86.F2.Prove.F5c.Callees V' 0 := by
  haveI := P.farOK
  obtain ⟨_, p_ap⟩ := P.app; obtain ⟨_, p_la⟩ := P.lam; obtain ⟨_, p_pi⟩ := P.pi; obtain ⟨_, p_so⟩ := P.sort
  obtain ⟨_, p_co⟩ := P.const; obtain ⟨_, p_fv⟩ := P.fvar; obtain ⟨_, p_le⟩ := P.letE; obtain ⟨_, p_pr⟩ := P.proj
  obtain ⟨_, p_ll⟩ := P.llist; obtain ⟨_, p_wr⟩ := P.wrap; obtain ⟨_, p_gf⟩ := P.genFix
  obtain ⟨_, p_su⟩ := P.subst; obtain ⟨_, p_ls⟩ := P.lsucc; obtain ⟨_, p_lm⟩ := P.lmax; obtain ⟨_, p_li⟩ := P.limax
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  have G := genPartG vi0
  exact
    { app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap
      swk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 p_ap
      new := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 p_ap
      lam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la
      pi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_pi
      keep := L.keep (ConLecheX86.F2.Compose.Bridge.wTg_keep vi0)
      sort := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native G (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_so hgf0))
      const := L.maker (fun _ t _ _ hm => by
          refine ⟨.e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat), by rw [Store.internC2_fixed rfl]; exact hm, fun w hw => ?_,
            fun _ h => by cases h⟩
          unfold cacheWords2 at hw
          split at hw
          · cases hw
          · exact hw)
        (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native G (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_co hgf0))
      fvar := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl (ConLecheX86.Link.mkFVar2_ok hm).2)
        (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native G (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_fv hgf0))
      letE := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native G (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_le))
      proj := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native G (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_pr))
      llist := fun hs => L.maker (fun _ _ _ _ hm => ⟨_, hm, fun w hw => by
          unfold cacheWords2 at hw
          split at hw
          · cases hw
          · exact hw, fun _ h => by cases h⟩)
        (ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native G
          (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 p_ll) hs)
      subst := ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets p_su _
        (L.maker (fun _ _ _ _ hm => oneL rfl hm)
          (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0)))
        (L.maker (fun _ _ _ _ hm => oneL rfl hm)
          (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0)))
        (L.maker (fun _ _ _ _ hm => oneL rfl hm)
          (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0)))
      wrap := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_wr
      decl := hd
      dm_le := by simp only [cStackSlack]; omega }

/-- `inst_lparams_gx` in such a view. -/
theorem gx_of (P : Places) {V' : Tables2} (c : ConLecheX86.F2.Prove.F5c.Callees V' 0) :
    (ConLecheX86.Hand.Lx.ilpGXC V').Meets 0 (Kraken.Labels.label! "inst_lparams_gx") :=
  let ⟨_, h⟩ := P.ilpx
  ConLecheX86.Hand.Prove.F5c.ILPX.inst_lparams_gx_meets h c

/-- `inst_lparams_ask` in such a view. -/
theorem ask_of (P : Places) {V' : Tables2} (c : ConLecheX86.F2.Prove.F5c.Callees V' 0) :
    (ConLecheX86.Hand.Lx.ilpAskC V').Meets 0 (Kraken.Labels.label! "inst_lparams_ask") :=
  let ⟨_, h⟩ := P.ilpx
  ConLecheX86.Hand.Prove.F5c.ILPX.inst_lparams_ask_meets h c

/-- `inst_lparams_x` in such a view, the live slots of kind 0 kept. -/
theorem ilpx_of (P : Places) {V' : Tables2} (c : ConLecheX86.F2.Prove.F5c.Callees V' 0) :
    (ConLecheX86.Hand.Lx.ilpXKC V').Meets 0 (Kraken.Labels.label! "inst_lparams_x") :=
  let ⟨_, h⟩ := P.ilpx
  let ⟨_, hi⟩ := P.ilp
  ConLecheX86.Hand.Prove.F5c.ILPXTop2.ilpx2_meets_ofK (ConLecheX86.Hand.Prove.F5c.ILPXCode2.code_eq_text ▸ h)
    (ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meetsK hi c) (ask_of P c)

/-- `wm_lv` in such a view. -/
theorem lv_of (P : Places) {V' : Tables2} (c : ConLecheX86.F2.Prove.F5c.Callees V' 0) :
    (ConLecheX86.F2.Prove.Walk.WmLv.wmLvC V').Meets 0 (Kraken.Labels.label! "wm_lv") :=
  let ⟨_, h⟩ := P.lv
  ConLecheX86.F2.Prove.Walk.WmLv.wm_lv_meets_code h (ilpx_of P c)

/-- **`wm_lv` in the view with the declaration words**: as the head machine calls it. -/
theorem lv_dw (P : Places) (vi0 : StoreTImg) :
    (ConLecheX86.F2.Prove.Walk.WmLv.wmLvC (dwT (wTg vi0))).Meets 0 (Kraken.Labels.label! "wm_lv") :=
  lv_of P (ilpCallees_of P (lifts_dwT _) fun _ _ _ h => h.2)

section
variable (P : Places) (st0 : Store) (vi0 : StoreTImg) (g : TblImg) (fe : EnvV)
include P

/-- What the walk of `inst_rev_range_m` calls, below the kept tables. -/
theorem calleesM_VT {dm : Nat} (hdm : 16 ≤ dm ∧ dm < 2 ^ 32) : ConLecheX86.F2.Prove.Walk.CalleesM (VT st0 vi0) dm :=
  haveI := P.farOK
  let ⟨_, h1⟩ := P.app; let ⟨_, h2⟩ := P.lam; let ⟨_, h3⟩ := P.pi; let ⟨_, h4⟩ := P.bvar
  let ⟨_, h5⟩ := P.letE; let ⟨_, h6⟩ := P.proj; let ⟨_, h7⟩ := P.wrap
  have cal := ConLecheX86.F2.Compose.Bridge.walkCallees_wk vi0 st0
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h1)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h2)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h3)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h4)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h5)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h6)
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn h7) hdm.2
  { app := cal.app
    appSwk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 h1
    appNew := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 h1
    lam := cal.lam
    pi := cal.pi
    keep := cal.keep
    bvar := cal.bvar
    letE := cal.letE
    proj := cal.proj
    wrap := cal.wrap
    zero := let ⟨_, h⟩ := P.zero; ConLecheX86.F2.Compose.Supply.ZeroWords.zero_words_meets h
    decl := cal.decl
    dm_lt := cal.dm_lt
    dm_ge := hdm.1 }

/-- **What the walk calls, in its view.** -/
theorem calleesM_at {dm : Nat} (hdm : 16 ≤ dm ∧ dm < 2 ^ 32) : ConLecheX86.F2.Prove.Walk.CalleesM (imN (VT st0 vi0) g fe) dm :=
  have c := calleesM_VT P st0 vi0 hdm
  have L := lifts_imN (VT st0 vi0) g fe
  { app := c.app
    appSwk := c.appSwk
    appNew := c.appNew
    lam := c.lam
    pi := c.pi
    keep := L.keep c.keep
    bvar := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl hm) c.bvar
    letE := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl hm) c.letE
    proj := L.maker (fun _ _ _ _ hm => oneE (fun _ _ h => by cases h) rfl hm) c.proj
    wrap := c.wrap
    zero := c.zero
    decl := fun st img vi h => c.decl st img vi.1 h.1
    dm_lt := c.dm_lt
    dm_ge := c.dm_ge }

/-- **What the level walk calls, in `inst_lr`'s view.** -/
theorem ilpCallees_at : ConLecheX86.F2.Prove.F5c.Callees (imL (VT st0 vi0) g fe) 0 :=
  ilpCallees_of P (lifts_all st0 vi0 g fe) fun _ _ _ h => h.1.1.2

/-- The same in the walk's view. -/
theorem ilpCallees_atN : ConLecheX86.F2.Prove.F5c.Callees (imN (VT st0 vi0) g fe) 0 :=
  ilpCallees_of P (lifts_allN st0 vi0 g fe) fun _ _ _ h => h.1.1.2

/-- `wm_lv` in `inst_lr`'s view. -/
theorem lv_at : (ConLecheX86.F2.Prove.Walk.WmLv.wmLvC (imL (VT st0 vi0) g fe)).Meets 0 (Kraken.Labels.label! "wm_lv") :=
  lv_of P (ilpCallees_at P st0 vi0 g fe)

/-- **What `inst_lr` itself calls besides its walk.** -/
theorem top_at (w : Walks) {dm : Nat} (hdm : 16 ≤ dm ∧ dm < 2 ^ 32) : ConLecheX86.F2.Prove.Walk.LrTopWays.TopCal (imL (VT st0 vi0) g fe) dm :=
  ⟨fun dd => ConLecheX86.F2.Prove.Walk.LrTop.imL_range fun g' => w.range (calleesM_VT P st0 vi0 (dm := ConLecheX86.F2.Prove.Walk.Lr.topRd) ⟨Nat.le_refl _, by decide⟩) g' dd,
    lv_at P st0 vi0 g fe⟩

/-- **What `inst_lr_go` calls**, in its view. -/
theorem cal_at (w : Walks) (p : ConLecheX86.F2.Prove.Walk.Lr.PinP) {dm : Nat} (hdm : dm < 2 ^ 32) (hsl : cStackSlack ≤ 48 + dm) :
    ConLecheX86.F2.Prove.Walk.Lr.CalleesL (imN (VT st0 vi0) g fe) (ConLecheX86.F2.Prove.Walk.Lr.lvSide p) dm :=
  let ⟨_, hl⟩ := P.lr
  let ⟨_, _, _, _, _, hlc, _, _⟩ := ConLecheX86.F2.Prove.Walk.Lr.lr_infix hl
  have cal := calleesM_at P st0 vi0 g fe ⟨by unfold cStackSlack at hsl; omega, hdm⟩
  { toCalleesM := cal
    rev := by
      have h := w.go (calleesM_at P st0 vi0 g fe (dm := dm - 672) ⟨by unfold cStackSlack at hsl; omega, by omega⟩)
      rwa [show ConLecheX86.F2.Prove.Walk.classRoom (dm - 672) = dm by unfold ConLecheX86.F2.Prove.Walk.classRoom; unfold cStackSlack at hsl; omega] at h
    lc := fun dd => ConLecheX86.F2.Prove.Walk.Lr.lr_lc_meets_of hlc (gx_of P (ilpCallees_atN P st0 vi0 g fe)) (lv_of P (ilpCallees_atN P st0 vi0 g fe)) hsl dd }

/-- **What `inst_lr_go_b` calls**, in its view: the makers and `inst_rev_go_b` at 672 bytes less. -/
theorem calB_at (w : Walks) (p : ConLecheX86.F2.Prove.Walk.Lr.PinP) {dm : Nat} (hdm : dm < 2 ^ 32) (hsl : cStackSlack ≤ 48 + dm) :
    ConLecheX86.F2.Prove.Walk.Lr.B.CalleesL (imN (VT st0 vi0) g fe) (ConLecheX86.F2.Prove.Walk.Lr.lvSide p) dm :=
  have cal := calleesM_at P st0 vi0 g fe (dm := dm - 672) ⟨by unfold cStackSlack at hsl; omega, by omega⟩
  { toCalleesM := cal
    rev := w.goB cal
    lc := (cal_at P st0 vi0 g fe w p hdm hsl).lc }

/-- **`inst_lr_go` in its view**, at every pinned pair and every reservation. -/
theorem go_at (w : Walks) (p : ConLecheX86.F2.Prove.Walk.Lr.PinP) {dm : Nat} (hdm : dm < 2 ^ 32) (hsl : cStackSlack ≤ 48 + dm) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Lr.lrGoC (imN (VT st0 vi0) g fe) (ConLecheX86.F2.Prove.Walk.Lr.lvSide p) dm dd).Meets dd
      (Kraken.Labels.label! "inst_lr_go") :=
  let ⟨_, hl⟩ := P.lr
  let ⟨_, _, _, _, _, _, hg, hgb⟩ := ConLecheX86.F2.Prove.Walk.Lr.lr_infix hl
  have cal := cal_at P st0 vi0 g fe w p hdm hsl
  ConLecheX86.F2.Prove.Walk.Lr.lrGo_meets hg cal hsl (ConLecheX86.F2.Prove.Walk.Lr.ntabR hg cal)
    (ConLecheX86.F2.Prove.Walk.Lr.B.missB hgb (calB_at P st0 vi0 g fe w p hdm hsl)) dd

end

/-- The room under a call of `inst_lr`: the knot's slack less the 48 bytes between its two readings. -/
def lrDm : Nat := cStackSlack - 48

omit [XHost] in
theorem lrDm_ge16 : 16 ≤ lrDm := by unfold lrDm cStackSlack; omega

omit [XHost] in
theorem lrDm_lt : lrDm < 2 ^ 32 := by unfold lrDm cStackSlack; omega

omit [XHost] in
theorem lrDm_ge : cStackSlack ≤ 48 + lrDm := by unfold lrDm cStackSlack; omega

omit [XHost] in
theorem lrDm_le : 48 + lrDm ≤ cStackSlack := by unfold lrDm cStackSlack; omega

end ConLecheX86.F2.Compose.Supply.LrSupply
