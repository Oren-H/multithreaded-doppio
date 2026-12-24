import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Std Std.ExtHashMap
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (LiveNm)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom CRecOK AgreeBelow entName entOff mapAt)

open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

/-! ## A consequence rule that reads the callee's return registers -/

section Refine

variable [XHost]

theorem meets_refine_res {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end Refine

/-! ## The record area grown by one CREC -/

theorem envRep_recGrow {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {ws' : List (BitVec 64)} {sz : Nat}
    (h : EnvRep st V img e) (hl : ws'.length = e.rws.length) (hsz : e.rt + sz ≤ e.rws.length)
    (hag : AgreeBelow e.rws ws' e.rt) : EnvRep st V img { e with rws := ws', rt := e.rt + sz } := by
  have hname : ∀ j, j < e.n → entName { e with rws := ws', rt := e.rt + sz } j = entName e j := by
    intro j hj
    have hj' : j < V.ovl.reverse.length := by rw [List.length_reverse, h.ovl_len]; exact hj
    have hk := h.ovl j (V.ovl.reverse[j]'hj') (List.getElem?_eq_getElem hj')
    have hb := hk.1
    show ConLecheX86.Prove.Store.fld (ws'.getD (entOff e j + 1) 0) 0 32 =
      ConLecheX86.Prove.Store.fld (e.rws.getD (entOff e j + 1) 0) 0 32
    rw [hag _ (by omega)]
  have hmap : ∀ j, j ≤ e.n → mapAt { e with rws := ws', rt := e.rt + sz } j = mapAt e j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [mapAt]
      rw [ih (by omega), hname j (by omega)]
      rfl
  exact { h with
    rt_le := by show e.rt + sz ≤ ws'.length; omega
    rb_geom := by
      show 0 < e.rb.toNat ∧ e.rb.toNat + 8 * ws'.length < 2 ^ 64
      rw [hl]; exact h.rb_geom
    rws_len := by show ws'.length = _; rw [hl]; exact h.rws_len
    ovl := fun j c hc => CRecOK.mono (ConLecheX86.Prove.Env.CRecOK.frame (h.ovl j c hc) hag)
      (Nat.le_add_right e.rt sz)
    map := by
      show e.mws = mapAt _ e.n
      rw [hmap e.n (Nat.le_refl _)]; exact h.map
    probe := fun j hj => by
      rw [hmap j (Nat.le_of_lt hj), hname j hj]; exact h.probe j hj
    fresh := fun j hj => by
      rw [hname j hj]; exact h.fresh j hj }

/-- The access facts of the environment after the make (the same bases and lengths). -/
theorem envAcc_recGrow [XHost] {e : EnvImg} {ws' : List (BitVec 64)} {o : Nat} (h : EnvAcc e)
    (hl : ws'.length = e.rws.length) : EnvAcc { e with rws := ws', rt := o } :=
  ConLecheX86.Prove.Env.EnvAcc.of_geom h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl⟩

/-- A handle that decodes as a name lies below `2^32` (the store's capacity, `Store.WF`). -/
theorem lt32_of_liveNm {st : Store} (hwf : st.WF2) {h : Handle} (hl : LiveNm st h) : h < 2 ^ 32 := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    have hl' : (st.decodeN h).isSome = true := hl
    rw [Store.decodeN, h0] at hl'
    simp at hl'
  obtain ⟨nd, hnd⟩ : ∃ nd, st.node? h = some nd := by
    unfold Store.viewN? at hne
    cases hh : st.node? h with
    | none => rw [hh] at hne; exact absurd rfl hne
    | some nd => exact ⟨nd, rfl⟩
  unfold Store.node? at hnd
  rw [Option.map_eq_some_iff] at hnd
  obtain ⟨ent, hent, -⟩ := hnd
  have h1 := (hwf.span h ent hent).2
  have h2 := Node.units_pos ent.node
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h2) h1) (Nat.le_trans h3 h4)

/-- **`DescAt` is a `DescAtG`** (the general one), when the CInfoH's handles are
live in a well-formed store (a CTOR's `induct` name is a u32: `fld · 0 32` of word 4 is the word). -/
theorem DescAt.toG {st : Store} (hwf : st.WF2) {b : Blk} {R : RO} {W : WR} {dw : List (BitVec 64)} {c : CInfoH}
    (hl : CInfoLive st c) (h : DescAt b R W dw c) : DescAtG b R W dw c := by
  match c, h, hl with
  | .indInfo cvF2 capsF2, h, _ =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | .ctorInfo cvF2 nP nF T, h, hl =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ := h
    have hT := lt32_of_liveNm hwf hl.2
    refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    show (dw.getD 4 0#64).toNat / 2 ^ 0 % 2 ^ 32 = T
    rw [h8, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hT]
  | .recInfo cvF2 mI rP isK rulesF2, h, _ =>
    obtain ⟨hr, h0, h1, h2, h3, h4, h5, h6, h7, -, h9, h10, -⟩ := h
    subst hr
    refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_, fun h => absurd h (Nat.lt_irrefl 0), Or.inl ⟨h10, fun _ h => ?_⟩⟩
    · show (dw.getD 5 0#64).toNat / 2 ^ 0 % 2 ^ 32 = 0
      rw [h9]; rfl
    · exact absurd h List.not_mem_nil

/-! ## The wrap -/

section Wrap

variable [XHost]

/-- **The area-0 F11 form over a descriptor `Dsc` from `crecMakeAC false`**, when `Dsc` gives `DescAtG` for the
live CInfoH of a well-formed store. -/
theorem cm0_of_AC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop)
    (nd : Nat)
    (hD : ∀ (st : Store) (b : Blk) (R : RO) (W' : WR) (dw : List (BitVec 64)) (c : CInfoH), st.WF2 →
      CInfoLive st c → Dsc b R W' dw c → DescAtG b R W' dw c)
    {d : Nat} {entry : Int64} (h : (crecMakeAC false).Meets d entry) :
    (cm0 W K I hI hN Dsc nd).Meets d entry := by
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdsc, hlive⟩, hrep, hφ, hlo, hneed, hroom⟩, hlen, htop⟩ := hargs
  obtain ⟨hkacc, hracc, ⟨hrd, hbacc, hro, hwr⟩, hstk⟩ := hacc
  have hok : StoreImgOK2 y.σ.store y.x.img := hrep.1
  have henv : EnvOKW y.fe y.σ.store y.x.img y.x.env := hrep.2.2.1
  refine ⟨⟨y.S, y.x.env, y.a.D, y.a.dw, y.a.c, none, y.a.b, y.a.R, y.a.W,
    fireOf y.a.b y.a.R y.a.W y.a.dw y.a.c⟩,
    (StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ false ∗
      IbRoom y.S y.rb y.rt y.rl ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗ EnvCells y.S y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (EnvCells y.S y.x.env ∗ ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W)) ∗
        ((StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ false ∗
          IbRoom y.S y.rb y.rt y.rl ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    exact Entails.of_eq (by ac_rfl)
  ·
    exact ⟨h14, hdi, hsi, ⟨⟨hD _ _ _ _ _ _ hok.wf2 hlive hdsc, rfl⟩, fireE_of_descG (hD _ _ _ _ _ _ hok.wf2 hlive hdsc)⟩,
      ⟨henv.rep.rt_le, hlen, henv.rep.rb_geom.2⟩, htop⟩
  ·
    exact ⟨hkacc.1.1, hkacc.2.2.1, hrd, hbacc, hro, hwr⟩
  ·
    intro s hres
    show (∃∗ ws' : List (BitVec 64), ∃∗ sz : Nat,
        ⌜CrecMadeWL y.x.env.rws ws' y.x.env.rt sz y.a.c none (fireOf y.a.b y.a.R y.a.W y.a.dw y.a.c)⌝ ∗
        (EnvCells y.S { y.x.env with rws := ws', rt := y.x.env.rt + sz } ∗
          ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W))) ∗ _ ⊢ _
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun ws' => ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun sz => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hmade => ?_
    obtain ⟨hl, hsz, hag, -, -, hcrec, -⟩ := hmade
    have hrep' : KRep (envTier W K I hI hN).V y.fe { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } }
        y.σ :=
      ⟨hrep.1, hrep.2.1, { henv with rep := envRep_recGrow henv.rep hl hsz hag }, hrep.2.2.2.1, hrep.2.2.2.2⟩
    have hgeom : IGeom (envTier W K I hI hN) y.x { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } } :=
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, (envTier W K I hI hN).V.tGeom_refl _, rfl,
        (envTier W K I hI hN).V.keptGeom_refl _,
        ConLecheX86.Prove.Env.EnvGrow.of_keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by first | exact hl | exact hl.symm⟩
          rfl rfl rfl⟩
    have hacc' : KAcc (envTier W K I hI hN).V y.S y.B
        { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } } :=
      ⟨hkacc.1, hkacc.2.1, envAcc_recGrow hkacc.2.2.1 hl, hkacc.2.2.2.1, hkacc.2.2.2.2⟩
    have hcr : CR0 { y.x.env with rws := ws', rt := y.x.env.rt + sz } s.regs.rax.toBitVec y.a.c :=
      ⟨y.x.env.rt, hres.1, hcrec⟩
    refine Entails.sepExists_right () (Entails.sepExists_right y.σ (Entails.sepExists_right
      { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } } (Entails.sepExists_right y.φ
        (Entails.sepExists_right y.rt ?_))))
    refine Entails.pure_right ⟨⟨rfl, trivial, hrep', hgeom, hacc', Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _,
      hroom⟩, hcr⟩ ?_
    show _ ⊢ (StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗
        EnvCells y.S { y.x.env with rws := ws', rt := y.x.env.rt + sz } ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W) ∗
        ⌜y.rt = y.rt⌝ ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [pure_sepConj_of_true rfl]
    exact Entails.of_eq (by ac_rfl)

theorem crecMakeGIC_of_AC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat) {d : Nat} {entry : Int64}
    (h : (crecMakeAC false).Meets d entry) : (crecMakeGIC W K I hI hN nd).Meets d entry :=
  cm0_of_AC W K I hI hN DescAtG nd (fun _ _ _ _ _ _ _ _ hd => hd) h

theorem crecMake0IC_of_AC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat) {d : Nat} {entry : Int64}
    (h : (crecMakeAC false).Meets d entry) : (crecMake0IC W K I hI hN nd).Meets d entry :=
  cm0_of_AC W K I hI hN DescAt nd (fun _ _ _ _ _ _ hwf hl hd => DescAt.toG hwf hl hd) h

theorem ib_crec_make_meets0_of (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat)
    (hA : (crecMakeAC false).Meets 0 (Kraken.Labels.label! "ib_crec_make")) :
    (crecMakeGIC W K I hI hN nd).Meets 0 (Kraken.Labels.label! "ib_crec_make") :=
  crecMakeGIC_of_AC W K I hI hN nd hA

theorem ib_crec_make_meets0_bare_of (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat)
    (hA : (crecMakeAC false).Meets 0 (Kraken.Labels.label! "ib_crec_make")) :
    (crecMake0IC W K I hI hN nd).Meets 0 (Kraken.Labels.label! "ib_crec_make") :=
  crecMake0IC_of_AC W K I hI hN nd hA

end Wrap

end ConLecheX86.F2.Prove.F11.Blk
