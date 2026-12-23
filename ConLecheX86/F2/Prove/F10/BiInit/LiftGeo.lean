import X86WP.Mech.Conseq
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.F10.BiInit.LiftHot
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.FrontT
import ConLecheX86.F2.Prove.F10.TabsGeo
import ConLecheX86.F2.Prove.Store.MkProjC2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (rg ac_pre_gen ac_pre_ext ac_pre_ll ac_post_ext ac_pre_bv ac_bv_post
  bvarAcc_of_eq genAcc_of_eq ac_gen_post)

namespace ConLecheX86.F2.Prove.F10.BiInit.Geo

open ConLecheX86.F2.Prove.F10.BiInit (ends_of_maker bvarOK_of_internC2)

variable [XHost]

/-! ## The lifts at `wTg i0` -/

theorem genPost_liftGGeo (i0 : StoreTImg) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw fw' : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (x : MkArgs2 (ConLecheX86.F2.Compose.Bridge.wTg i0))
    (hgeo : ConLecheX86.F2.Prove.View.wTGeom i0 x.vi) {m : Option (Handle × Store)} {p : Nat}
    {t s : MachineData}
    (hm : model x.st t = m) (hbk : ∀ h st', m = some (h, st') → BvarOK st' x.vi.bv)
    (hfw : ∀ w ∈ fw', w ∈ fw) (hga : GenAcc x.vi.gen) (hba : BvarAcc x.vi.bv)
    (hpz : ∀ st' img', m = some (s.regs.rax.toBitVec.toNat, st') → Grow2 x.img img' → Pad02 x.img img' p →
      Store.PadsOK2 x.st x.img.us → Store.PadsOK2 st' img'.us) {F : SepProp} (hF : F = E t) :
    GenMadePost2 m x.img x.vi.gen fw p t s ∗ (BvarCells t.regs.r14.toBitVec x.vi.bv ∗ F) ⊢
      (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) need model fw' E eacc).post x t s := by
  subst hF
  unfold GenMadePost2
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun st' => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun img' => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun g' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hm', hok', hg', hp', hgr, hb, hl, hfw0, hpad⟩ => ?_
  have hb' : BvarOK st' x.vi.bv := hbk _ _ hm'
  refine Entails.sepExists_right st' (Entails.sepExists_right img'
    (Entails.sepExists_right (⟨x.vi.bv, g'⟩ : StoreTImg) ?_))
  refine Entails.pure_right ⟨hm ▸ hm', hok', ⟨⟨hb', hg', hp'⟩, hgeo.1, hb.trans hgeo.2.1, hl.trans hgeo.2.2⟩,
    ⟨hba, genAcc_of_eq hga hb hl⟩, hgr, fun w hw => hfw0 w (hfw w hw), hpz st' img' hm' hgr hpad⟩ ?_
  show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗
      (BvarCells t.regs.r14.toBitVec x.vi.bv ∗ E t) ⊢
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
      (BvarCells t.regs.r14.toBitVec x.vi.bv ∗ GenCells t.regs.r14.toBitVec g') ∗ E t
  rw [ac_gen_post]
  exact Entails.refl _

theorem genPost_liftGeo (i0 : StoreTImg) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw fw' : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (x : MkArgs2 (ConLecheX86.F2.Compose.Bridge.wTg i0))
    (hgeo : ConLecheX86.F2.Prove.View.wTGeom i0 x.vi) {v : Node} {t s : MachineData}
    (hm : model x.st t = x.st.intern2 v) (hok : StoreImgOK2 x.st x.img) (hbv : BvarOK x.st x.vi.bv)
    (hv : ∀ i, v ≠ .e (.bvar i))
    (hfw : ∀ w ∈ fw', w ∈ fw) (hga : GenAcc x.vi.gen) (hba : BvarAcc x.vi.bv) {F : SepProp} (hF : F = E t) :
    GenMadePost2 (x.st.intern2 v) x.img x.vi.gen fw s.regs.rax.toBitVec.toNat t s ∗
        (BvarCells t.regs.r14.toBitVec x.vi.bv ∗ F) ⊢
      (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) need model fw' E eacc).post x t s :=
  genPost_liftGGeo i0 x hgeo hm (fun _ _ e => hbv.of_intern2 hok.wf hv e) hfw hga hba
    (fun _ _ e hg hpad => Store.PadsOK2.intern2_ok hok e hg hpad) hF

theorem bvarPost_liftGeo (i0 : StoreTImg) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (x : MkArgs2 (ConLecheX86.F2.Compose.Bridge.wTg i0))
    (hgeo : ConLecheX86.F2.Prove.View.wTGeom i0 x.vi) {i : Nat} {t s : MachineData}
    (hm : model x.st t = x.st.mkBVar2 i) (hok : StoreImgOK2 x.st x.img)
    (hg : GenOKx x.st x.vi.gen) (hp : PayloadOK2 x.st x.img.us) (hga : GenAcc x.vi.gen)
    (hba : BvarAcc x.vi.bv) {F : SepProp} (hF : F = E t) :
    (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ bv' : BvarImg,
      ⌜x.st.mkBVar2 i = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ BvarOK st' bv' ∧
        Grow2 x.img img' ∧ bv'.base = x.vi.bv.base ∧ Fresh02 x.img img' s.regs.rax.toBitVec.toNat 2 ∧
        Pad02 x.img img' s.regs.rax.toBitVec.toNat⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ BvarCells t.regs.r14.toBitVec bv')) ∗
      (GenCells t.regs.r14.toBitVec x.vi.gen ∗ F) ⊢
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) need model [2] E eacc).post x t s := by
  subst hF
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun st' => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun img' => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun bv' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hm', hok', hb', hgr, hbase, hfr, hpad⟩ => ?_
  have hwf := hok.wf
  have hvg : inGen (.e (.bvar i)) = false := by simp [inGen, genFixed, genVar]
  refine Entails.sepExists_right st' (Entails.sepExists_right img'
    (Entails.sepExists_right (⟨bv', x.vi.gen⟩ : StoreTImg) ?_))
  refine Entails.pure_right ⟨hm ▸ hm', hok', ⟨⟨hb', hg.of_intern2_nonGen hwf hvg hm',
    hp.of_intern_nonGen hok hvg hm' hgr⟩, hbase.trans hgeo.1, hgeo.2.1, hgeo.2.2⟩,
    ⟨bvarAcc_of_eq hba hbase, hga⟩, hgr,
    fun w hw => by rw [List.mem_singleton.mp hw]; exact hfr, Store.PadsOK2.intern2_ok hok hm' hgr hpad⟩ ?_
  show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ BvarCells t.regs.r14.toBitVec bv') ∗
      (GenCells t.regs.r14.toBitVec x.vi.gen ∗ E t) ⊢
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
      ((BvarCells t.regs.r14.toBitVec bv' ∗ GenCells t.regs.r14.toBitVec x.vi.gen) ∗ E t)
  rw [ac_bv_post]
  exact Entails.refl _

/-- **`hotPost_lift` at `wTg i0`**: a hot maker returns the image as it was. -/
theorem hotPost_liftGeo (i0 : StoreTImg) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (x : MkArgs2 (ConLecheX86.F2.Compose.Bridge.wTg i0))
    (hgeo : ConLecheX86.F2.Prove.View.wTGeom i0 x.vi) {v : Node} {t s : MachineData}
    (hm : model x.st t = x.st.intern2 v) (hok : StoreImgOK2 x.st x.img)
    (hvok : BvarOK x.st x.vi.bv ∧ GenOKx x.st x.vi.gen ∧ PayloadOK2 x.st x.img.us)
    (hvg : inGen v = false) (hv : ∀ i, v ≠ .e (.bvar i)) (hacc : BvarAcc x.vi.bv ∧ GenAcc x.vi.gen) {F : SepProp}
    (hF : F = E t) :
    (∃∗ st' : Store, ∃∗ img' : StoreImg2,
      ⌜x.st.intern2 v = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img'⌝ ∗
        StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img') ∗
      ((BvarCells t.regs.r14.toBitVec x.vi.bv ∗ GenCells t.regs.r14.toBitVec x.vi.gen) ∗ F) ⊢
      (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) need model [] E eacc).post x t s := by
  subst hF
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun st' => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun img' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hm', hok', hgr⟩ => ?_
  have hwf := hok.wf
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right x.vi ?_))
  refine Entails.pure_right ⟨hm ▸ hm', hok', ⟨⟨hvok.1.of_intern2 hwf hv hm',
    hvok.2.1.of_intern2_nonGen hwf hvg hm', hvok.2.2.of_intern_nonGen hok hvg hm' hgr⟩, hgeo⟩, hacc, hgr,
    fun w hw => absurd hw (List.not_mem_nil), Store.PadsOK2.hot_ok hok hvg hv hm' hgr⟩ ?_
  exact Entails.refl _

/-- The post of a T_GEN maker's lift at `wTg i0`: `genPost_liftGeo`, its side goals closed. -/
local macro "gen_post2G " hok:term:max ", " hb:term:max ", " hacc:term:max ", " hgeo:term:max : tactic =>
  `(tactic| (apply ConLecheX86.F2.Prove.F10.BiInit.Geo.genPost_liftGeo _ _ $hgeo <;> first
      | rfl | exact $hok | exact $hb | decide | exact fun _ hw => hw | (intro _ e; cases e; done)
      | exact ($hacc).2.1.1 | exact ($hacc).2.1.2))

/-! ## The fifteen makers at `wTg i0` -/

theorem nanon_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nanon") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, -⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨hok, hg, hp⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem lzero_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lzero") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, -⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨hok, hg, hp⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem nstr_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeN (rg t.regs.rdi)).isSome ∧ (st.decodeS (rg t.regs.rsi)).isSome)
      (fun st t => st.mkNStr2 (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_nstr") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hn1, hn2⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hn1, hn2, rfl, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem lsucc_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeL (rg t.regs.rdi)).isSome)
      (fun st t => st.mkLSucc2 (rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hn⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp,
    ac_pre_gen _ _ _ _, ⟨⟨hok, hg, hp⟩, hn, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem lmax_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeL (rg t.regs.rdi)).isSome ∧ (st.decodeL (rg t.regs.rsi)).isSome)
      (fun st t => st.mkLMax2 (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lmax") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hn1, hn2⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hn1, hn2, rfl, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem lparam_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeN (rg t.regs.rdi)).isSome)
      (fun st t => st.mkLParam2 (rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lparam") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hn⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp,
    ac_pre_gen _ _ _ _, ⟨⟨hok, hg, hp⟩, hn, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem sort_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeL (rg t.regs.rdi)).isSome)
      (fun st t => st.mkSort2 (rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_sort") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hn⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp,
    ac_pre_gen _ _ _ _, ⟨⟨hok, hg, hp⟩, hn, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem const_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN (rg t.regs.rdi)).isSome ∧
        (st.decodeLs (rg t.regs.rsi)).isSome)
      (fun st t => st.mkConst2 (rg t.regs.rdi) (rg t.regs.rsi)) [2, 3]).Meets 0
      (Kraken.Labels.label! "st_mk_const") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hd, hn1, hn2⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hd, hn1, hn2, rfl, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem proj_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN (rg t.regs.rdi)).isSome ∧
        (st.decodeE (rg t.regs.rdx)).isSome)
      (fun st t => st.mkProj2 (rg t.regs.rdi) (rg t.regs.rsi) (rg t.regs.rdx)) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_proj") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hd, hn1, hn2⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi, rg t.noMem.regs.rdx⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hd, hn1, hn2, rfl, rfl, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem fvar_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkFVar2 (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hn⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ emp, ac_pre_gen _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hn, rfl, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  gen_post2G hok, hb, hacc, hgeo

theorem str_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str")) (x : String)
    (bs : List (BitVec 8)) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun _ _ t => bs = (utf8Bytes x).map UInt8.toBitVec ∧ rg t.regs.rsi = bs.length)
      (fun st _ => st.internSC2 x) [] (fun t => t.regs.rdi.toBitVec ↦ᵣ bs)
      (fun t => RdOK t.regs.rdi.toBitVec bs.length)).Meets 0 (Kraken.Labels.label! "st_intern_str") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hbs, hl⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, x, bs⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ext _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hbs, hl⟩, ⟨hacc.1, hacc.2.1.2, hacc.2.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  have hbk : ∀ h st', y.st.internSC2 x = some (h, st') → BvarOK st' y.vi.bv :=
    fun _ _ e => bvarOK_of_internC2 (v := .s x) hok.wf hb (by intro i e'; cases e') e
  exact genPost_liftGGeo i0 (model := fun st _ => st.internSC2 x) y hgeo rfl hbk (fun _ hw => hw) hacc.2.1.2 hacc.2.1.1
    (fun _ _ e hg hpad => Store.PadsOK2.internC2_ok hok rfl e hg hpad) rfl

theorem llist_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist")) (us : List (BitVec 32)) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (∀ h ∈ us, (st.decodeL h.toNat).isSome) ∧ rg t.regs.rsi = us.length)
      (fun st _ => st.internLsC2 (us.map (·.toNat))) [] (fun t => ConLecheX86.Prove.Store.pointsToWords32 t.regs.rdi.toBitVec us)
      (fun t => RdOK t.regs.rdi.toBitVec (4 * us.length))).Meets 0 (Kraken.Labels.label! "st_mk_llist") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hus, hl⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, us⟩, BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ll _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hus, hl⟩, ⟨hacc.1, hacc.2.1.2, hacc.2.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  have hbk : ∀ h st', y.st.internLsC2 (us.map (fun u : BitVec 32 => u.toNat)) = some (h, st') →
      BvarOK st' y.vi.bv :=
    fun _ _ e => bvarOK_of_internC2 (v := .ls (us.map (fun u : BitVec 32 => u.toNat))) hok.wf hb
      (by intro i e'; cases e') e
  exact genPost_liftGGeo i0 (model := fun st _ => st.internLsC2 (us.map (fun u : BitVec 32 => u.toNat))) y hgeo rfl hbk
    (fun _ hw => hw) hacc.2.1.2 hacc.2.1.1
    (fun _ _ e hg hpad => Store.PadsOK2.internC2_ok hok rfl e hg hpad) rfl

theorem bvar_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun _ _ _ => True) (fun st t => st.mkBVar2 (rg t.regs.rdi)) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_bvar") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, -⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.bv, rg t.noMem.regs.rdi⟩, GenCells t.noMem.regs.r14.toBitVec y.vi.gen ∗ emp,
    ac_pre_bv _ _ _ _, ⟨hok, hb, rfl⟩, ⟨hacc.1, hacc.2.1.1⟩, fun s => ?_, fun _ _ => trivial,
    fun _ _ he => ⟨he.2.1, he.2.2, he.1.2.1, he.1.2.2.1, he.1.2.2.2.1, he.1.2.2.2.2⟩⟩
  apply bvarPost_liftGeo i0 y hgeo
  · rfl
  · exact hok
  · exact hg
  · exact hp
  · exact hacc.2.1.2
  · exact hacc.2.1.1
  · rfl

theorem bin_vcG (i0 : StoreTImg) {mk : Store → Handle → Handle → Option (Handle × Store)} {lbl : Int64}
    (node : Handle → Handle → Node) (hmk : ∀ st f a, mk st f a = st.intern2 (node f a))
    (hvg : ∀ f a, inGen (node f a) = false) (hv : ∀ f a i, node f a ≠ .e (.bvar i))
    (h : (ConLecheX86.F2.Prove.Store.binC mk).Meets 0 lbl) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => mk st (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 lbl := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨hvok, hgeo⟩, hn1, hn2⟩ := hargs
  refine ⟨⟨y.st, y.img, rg t.noMem.regs.rdi, rg t.noMem.regs.rsi⟩,
    (BvarCells t.noMem.regs.r14.toBitVec y.vi.bv ∗ GenCells t.noMem.regs.r14.toBitVec y.vi.gen) ∗ emp,
    Entails.refl _, ⟨hok, hn1, hn2, rfl, rfl⟩, hacc.1, fun s => ?_, fun _ _ => trivial, fun _ _ he => he⟩
  have e := hmk y.st (rg t.noMem.regs.rdi) (rg t.noMem.regs.rsi)
  show (∃∗ st' : Store, ∃∗ img' : StoreImg2,
      ⌜mk y.st (rg t.noMem.regs.rdi) (rg t.noMem.regs.rsi) = some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ Grow2 y.img img'⌝ ∗
      StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img') ∗ _ ⊢ _
  rw [e]
  apply hotPost_liftGeo i0 y hgeo e hok hvok (hvg _ _) (hv _ _) hacc.2.1
  rfl

theorem app_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkApp2 (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  bin_vcG i0 (mk := Store.mkApp2) (fun f a => .e (.app f a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ e => nomatch e) h

theorem lam_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkLam2 (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  bin_vcG i0 (mk := Store.mkLam2) (fun f a => .e (.lam f a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ e => nomatch e) h

theorem pi_vcG (i0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0) (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
      (fun st t => st.mkForallE2 (rg t.regs.rdi) (rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  bin_vcG i0 (mk := Store.mkForallE2) (fun f a => .e (.forallE f a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ e => nomatch e) h

/-! ## A maker at an equivalent predicate, and the front's view with the places -/

/-- **A maker at `V` is a maker at `V` with an equivalent predicate**. -/
theorem mkVC2_ok {V : Tables2} (ok2 : Store → StoreImg2 → V.Img → Prop)
    (h21 : ∀ st img vi, ok2 st img vi → V.ok st img vi) (h12 : ∀ st img vi, V.ok st img vi → ok2 st img vi)
    {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)}
    {fw : List Nat} {E : MachineData → SepProp} {eacc : MachineData → Prop} {d : Nat} {e : Int64}
    (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 { V with ok := ok2 } need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, hv, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, h21 _ _ _ hv, hneed⟩, hacc, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  · rw [sepConj_emp]
    exact entails_refl _
  · intro s
    rw [sepConj_emp]
    simp only [mkVC2]
    refine sepExists_elim fun st' => ?_
    refine sepExists_elim fun img' => ?_
    refine sepExists_elim fun vi' => ?_
    refine pure_elim fun ⟨hmod, hso', hv', hva', hg, hfr⟩ => ?_
    intro hp hh
    exact sepExists_intro st' hp (sepExists_intro img' hp (sepExists_intro vi' hp
      (pure_intro ⟨hmod, hso', h12 _ _ _ hv', hva', hg, hfr⟩ hp hh)))

/-- **A maker at `wTg i0.1` is a maker at the front's view with the places of `i0`**: the limb cells are
a frame (`mkVC_limbT`), and the two predicates are the same conjuncts. -/
theorem mk_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)}
    {fw : List Nat} {E : MachineData → SepProp} {eacc : MachineData → Prop} {d : Nat} {e : Int64}
    (hm : (mkVC2 (ConLecheX86.F2.Compose.Bridge.wTg i0.1) need model fw E eacc).Meets d e) :
    (mkVC2 (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V need model fw E eacc).Meets d e :=
  mkVC2_ok (V := ConLecheX86.F2.Compose.Bridge.limbT (ConLecheX86.F2.Compose.Bridge.wTg i0.1)
      (ConLecheX86.Prove.View.WholeM.limbW M.toLMap) (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M))
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V.ok
    (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    (ConLecheX86.F2.Compose.Bridge.mkVC_limbT _ _ hm)

theorem biMakers_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (hstr : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hnanon : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (hlzero : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hlmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hlparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hllist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hsort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hconst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hbvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hfvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hproj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    ConLecheX86.F2.Prove.F10.BiInit.BiMakers0
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)) where
  str := fun x bs => mk_geo M i0 (str_vcG i0.1 hstr x bs)
  nanon := mk_geo M i0 (nanon_vcG i0.1 hnanon)
  nstr := mk_geo M i0 (nstr_vcG i0.1 hnstr)
  lzero := mk_geo M i0 (lzero_vcG i0.1 hlzero)
  lsucc := mk_geo M i0 (lsucc_vcG i0.1 hlsucc)
  lmax := mk_geo M i0 (lmax_vcG i0.1 hlmax)
  lparam := mk_geo M i0 (lparam_vcG i0.1 hlparam)
  llist := fun us => mk_geo M i0 (llist_vcG i0.1 hllist us)
  sort := mk_geo M i0 (sort_vcG i0.1 hsort)
  const := mk_geo M i0 (const_vcG i0.1 hconst)
  bvar := mk_geo M i0 (bvar_vcG i0.1 hbvar)
  fvar := mk_geo M i0 (fvar_vcG i0.1 hfvar)
  app := mk_geo M i0 (app_vcG i0.1 happ)
  lam := mk_geo M i0 (lam_vcG i0.1 hlam)
  pi := mk_geo M i0 (pi_vcG i0.1 hpi)
  proj := mk_geo M i0 (proj_vcG i0.1 hproj)

end ConLecheX86.F2.Prove.F10.BiInit.Geo
