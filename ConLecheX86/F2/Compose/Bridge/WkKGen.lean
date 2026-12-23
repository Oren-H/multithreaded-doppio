import ConLecheX86Text.Version14
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Compose.Bridge.Inst1
import AsmRead
import Kraken.X64.Parser
import ConLecheX86.M4b.Proof.Facts.ExprOps
import X86WP.Loop.Tactic
import ConLecheX86.F2.Compose.Bridge.DropVarsK
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.Bridge.Inst1
import ConLecheX86.F2.Compose.Bridge.Sort
import ConLecheX86.F2.Prove.F11.G0.DropVars
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

section Laws

variable (T : ConLecheX86.F2.Prove.F11.TierI) (G : TGen T.V) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat)
  (lim : BitVec 64) (nw : Nat) (ee : Bool)

def wkKFr (B S : BitVec 64) (wi : WkImg T.V) : SepProp :=
  (G.fr S wi.x.tv ∗ T.V.envCells S B wi.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) wi.x.hs ∗
    T.V.keptCells S B wi.x.kept) ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ ee

theorem wkK_cells_gen (B S : BitVec 64) (wi : WkImg T.V) :
    (WkK T fe σ0 x0 φ0 lim nw ee).cells B S wi ⊢
      (StoreCells2 B S wi.x.img ∗ GenCells S (G.gen wi.x.tv)) ∗ wkKFr T G lim ee B S wi := by
  rw [wkK_cells]
  unfold ConLecheX86.F2.Prove.F7.KCells wkKFr
  refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (G.cells S wi.x.tv)))) ?_
  xentU

theorem wkK_ok_gen (st : Store) (wi : WkImg T.V) (h : (WkK T fe σ0 x0 φ0 lim nw ee).ok st wi) :
    GenImgsOK2 st wi.x.img (G.gen wi.x.tv) :=
  ⟨h.1.1.1, G.ok h.1.1.2.1, T.V.payload h.1.1.2.1⟩

theorem wkK_acc_gen (B S : BitVec 64) (wi : WkImg T.V) (h : (WkK T fe σ0 x0 φ0 lim nw ee).acc B S wi) :
    StoreAcc2 B S wi.x.img ∧ GenAcc (G.gen wi.x.tv) :=
  ⟨h.1, G.acc h.2.1⟩

/-- **A make keeps an image of `WkK`**, the environment's included: the image is the old one with the store
image and T_GEN replaced, so its `env` is unchanged and the view's extra component is `rfl`. -/
theorem wkK_made (B S lo : BitVec 64) (st st' : Store) (wi : WkImg T.V) (v : Node) (h : Handle) (img' : StoreImg2)
    (g' : GenImg) (hok : (WkK T fe σ0 x0 φ0 lim nw ee).ok st wi)
    (hwa : (WkK T fe σ0 x0 φ0 lim nw ee).acc B S wi) (hlok : (WkK T fe σ0 x0 φ0 lim nw ee).lok wi lo)
    (hint : st.internC2 v = some (h, st')) (hso : StoreImgOK2 st' img') (hgo : GenOKx st' g')
    (hpo : PayloadOK2 st' img'.us) (hgr : Grow2 wi.x.img img')
    (hgb : g'.base = (G.gen wi.x.tv).base) (hgl : g'.lg = (G.gen wi.x.tv).lg)
    (hv : inGen v = true) (hfix : v.chunk2 = false) (hk : st.KidsOK v)
    (hf : ∀ w ∈ ConLecheX86.Prove.F7.cacheWords v, Fresh02 wi.x.img img' h w)
    (hpz : ConLecheX86.Model.Store.PadsOK2 st wi.x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    ∃ wi', (WkK T fe σ0 x0 φ0 lim nw ee).ok st' wi' ∧ (WkK T fe σ0 x0 φ0 lim nw ee).acc B S wi' ∧
      (WkK T fe σ0 x0 φ0 lim nw ee).lok wi' lo ∧
      ((StoreCells2 B S img' ∗ GenCells S g') ∗ wkKFr T G lim ee B S wi ⊢
        (WkK T fe σ0 x0 φ0 lim nw ee).cells B S wi') := by
  obtain ⟨⟨⟨hso0, htok, henv, hh, hkept⟩, hx0, ⟨hgeo, htg, hhs, hkg⟩, hφ, hpk0⟩, henv0⟩ := hok
  obtain ⟨hsa, hta, hea, hra, hka⟩ := hwa
  have hext : st.Ext st' := ext_of_intern hso0.wf hfix hint
  have hstep : StoreStep2 st st' wi.x.img img' := storeStep_of_intern hso0 hfix hk hint hf hgr
  refine ⟨⟨{ wi.x with img := img', tv := G.upd wi.x.tv g' }, wi.φ⟩,
    ⟨⟨⟨hso, G.made htok hso0 hv hfix hint hso hgo hpo hgr hpz,
      T.V.env_step henv hso0 hext hstep, T.V.h_step hh hext,
      (by first | exact T.V.kept_step (σ := { σ0 with store := st }) hkept hso0 hext hstep
                | exact T.V.kept_step (σ := { σ0 with store := st }) hkept hext hstep)⟩,
      Store.Ext.trans hx0 hext,
      ⟨⟨hgr.len.trans hgeo.1, Nat.le_trans hgeo.2.1 hgr.top, ?_⟩, T.V.tGeom_trans htg (G.upd_geom hgb hgl), hhs,
        hkg⟩, hφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hx0 hext hpk0 (ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso0.top hgr.old)⟩, henv0⟩,
    ⟨StoreAcc2.of_grow hsa hgr, G.upd_acc hta hgb hgl, hea, hra, hka⟩, hlok, ?_⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hgr.tabs
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hgeo.2.2
    exact ⟨t1.trans u1, t2.trans u2, t3.trans u3, t4.trans u4, t5.trans u5, t6.trans u6⟩
  · rw [wkK_cells]
    unfold ConLecheX86.F2.Prove.F7.KCells wkKFr
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left
      (G.upd_cells S wi.x.tv g'))))
    xentU

/-- **`GenLaws` at `WkK`**, for every tier whose knot view's other tables have a T_GEN part. -/
def genLaws_wkK : GenLaws (WkK T fe σ0 x0 φ0 lim nw ee) where
  img wi := wi.x.img
  gen wi := G.gen wi.x.tv
  fr := wkKFr T G lim ee
  cells := wkK_cells_gen T G fe σ0 x0 φ0 lim nw ee
  ok := wkK_ok_gen T G fe σ0 x0 φ0 lim nw ee
  acc := wkK_acc_gen T G fe σ0 x0 φ0 lim nw ee
  made B S lo st st' wi v h img' g' hok hwa hlok hint hso hgo hpo hgr hgb hgl hv hfix hk hf hpz :=
    wkK_made T G fe σ0 x0 φ0 lim nw ee B S lo st st' wi v h img' g' hok hwa hlok hint hso hgo hpo hgr hgb hgl
      hv hfix hk hf hpz

end Laws

/-! ## B7 at `WkK` -/

/-- `wkK_cells` at an image of the view's own type. -/
theorem wkK_cells_img (T : ConLecheX86.F2.Prove.F11.TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat)
    (lim : BitVec 64) (nw : Nat) (ee : Bool) (B S : BitVec 64) (wi : (WkK T fe σ0 x0 φ0 lim nw ee).Img) :
    (WkK T fe σ0 x0 φ0 lim nw ee).cells B S wi =
      (KCells T.V S B wi.x ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ ee) :=
  wkK_cells T fe σ0 x0 φ0 lim nw ee B S wi

theorem inst1WC_wkK_of_inst1C (T : ConLecheX86.F2.Prove.F11.TierI) {nd nw : Nat} (hnd : nd ≤ nw) (fe : EnvV)
    (σ0 : RState) (x0 : KImg T.V) {φ0 : Nat} (hφ0 : φ0 ≤ fuelTop) (lim : BitVec 64) (ee : Bool) {d : Nat}
    {l : Int64} (hm : (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd).Meets d l) :
    (@ConLecheX86.F2.Prove.F11.G0.inst1WC _ RState T.I (WkK T fe σ0 x0 φ0 lim nw ee)).Meets d l := by
  letI : IndCtx RState := T.I
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨⟨hrep, hx0, hgeo, hφ, hpk0⟩, henv0⟩, _, ⟨_, _, hle, hlv⟩, hlok, hneed⟩ := hargs
  obtain ⟨hka, hsa⟩ := hacc
  refine ⟨(⟨t.regs.r14.toBitVec, t.regs.r15.toBitVec, fe, y.wi.x, { σ0 with store := IndCtx.store y.s }, y.wi.φ,
      ee, y.lo, lim, ⟨t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat⟩⟩ :
      KArgs T.V HHN), emp,
    ?_, ⟨rfl, rfl, ⟨rfl, rfl, rfl, hle, hlv⟩, hrep, Nat.le_trans hφ hφ0, Nat.le_trans hφ hφ0, hlok,
      Nat.le_trans (Nat.add_le_add_left hnd _) hneed⟩, ⟨hka, trivial, hsa⟩, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  ·
    show (WkK T fe σ0 x0 φ0 lim nw ee).cells t.regs.r15.toBitVec t.regs.r14.toBitVec y.wi ∗
        G0.StackMem y.lo t.noMem ⊢
      (KCells T.V t.regs.r14.toBitVec t.regs.r15.toBitVec y.wi.x ∗
        ConLecheX86.Prove.F7.KnotWords t.regs.r14.toBitVec lim y.wi.φ ee ∗ emp ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ emp
    rw [wkK_cells_img]
    simp only [G0.StackMem, SepProp.sepConj_assoc]
    xentU
  ·
    intro s
    show (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
        ⌜@instantiate1FastF2 RState T.I coreWalkFuel t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
            t.regs.rdx.toBitVec.toNat { σ0 with store := IndCtx.store y.s } = .ok (v, σ') ∧ resH v σ' s ∧
          KRep T.V fe x' σ' ∧ KGeom T.V y.wi.x x' ∧
          ({ σ0 with store := IndCtx.store y.s } : RState).store.Ext σ'.store ∧ φ' ≤ y.wi.φ ∧
          ConLecheX86.F2.Prove.F7.KPadsKept ({ σ0 with store := IndCtx.store y.s } : RState).store σ'.store
            y.wi.x.img x'.img⌝ ∗
        (KCells T.V t.regs.r14.toBitVec t.regs.r15.toBitVec x' ∗
          ConLecheX86.Prove.F7.KnotWords t.regs.r14.toBitVec lim φ' ee ∗ emp ∗
            memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗ emp ⊢ _
    rw [sepExists_sepConj]; refine sepExists_elim fun v => ?_
    rw [sepExists_sepConj]; refine sepExists_elim fun σ' => ?_
    rw [sepExists_sepConj]; refine sepExists_elim fun x' => ?_
    rw [sepExists_sepConj]; refine sepExists_elim fun φ' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, ⟨hrax, _⟩, hrep', hkg, hx', hφ', hx'_pk⟩ => ?_
    unfold instantiate1FastF2 at hrun
    obtain ⟨st', hf, rfl⟩ := runStoreW_inv hrun
    rw [T.store_eq] at hf
    have hrun' := runStoreW_of (σ := RState) (s := y.s) (f := (inst1WF2 · t.regs.rdi.toBitVec.toNat
      t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat)) hf
    rw [← hrax] at hrun'
    rw [T.setStore_eq] at hrep' hx' hx'_pk
    refine Entails.sepExists_right (IndCtx.setStore y.s st') (Entails.sepExists_right ⟨x', φ'⟩ ?_)
    refine entails_trans ?_ (SepProp.pure_intro ⟨hrun', ⟨⟨?_, ?_, igeom_kgeom T hgeo hkg,
      Nat.le_trans hφ' hφ, ?_⟩, hkg.2.2.1.trans henv0⟩, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hkg, hlok⟩)
    · rw [wkK_cells]
      simp only [G0.StackMem, SepProp.sepConj_assoc]
      xentU
    · show KRep T.V fe x' { σ0 with store := T.I.store (T.I.setStore y.s st') }
      rw [T.setStore_eq, T.store_eq]; exact hrep'
    · show σ0.store.Ext (T.I.store (T.I.setStore y.s st'))
      rw [T.setStore_eq, T.store_eq]; exact Store.Ext.trans hx0 hx'
    · show ConLecheX86.F2.Prove.F7.KPadsKept σ0.store (T.I.store (T.I.setStore y.s st')) x0.img x'.img
      rw [T.setStore_eq, T.store_eq]; exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hx0 hx' hpk0 hx'_pk

/-! ## The row's result -/

theorem dropVarsK_meets (T : ConLecheX86.F2.Prove.F11.TierI) (G : TGen T.V) {nd nw : Nat} (hnd : 32 + nw ≤ nd)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_drop_vars k)
    (hlz : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C T nw).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars") := by
  letI : IndCtx RState := T.I
  letI := dvLaw T
  refine dropVarsK_of_dropVarsC T hnd (fun fe σ0 x0 φ0 hφ0 lim ee => ?_)
  have hss : ∀ (s : RState) (st : Store), IndCtx.store (IndCtx.setStore s st) = st := by
    intro s st; rw [T.setStore_eq, T.store_eq]
  exact ConLecheX86.F2.Prove.F11.G0.DropVars.ib_drop_vars_meets (σ := RState)
    (WkK T fe σ0 x0 φ0 lim nw ee) hk
    (lzeroWC_of_mkLZeroC (σ := RState) (genLaws_wkK T G fe σ0 x0 φ0 lim nw ee) hss hlz)
    (ConLecheX86.F2.Compose.Bridge.sortWC_of_mkSortC (σ := RState) (genLaws_wkK T G fe σ0 x0 φ0 lim nw ee) hss hso)
    (inst1WC_wkK_of_inst1C T (Nat.le_refl nw) fe σ0 x0 hφ0 lim ee hi1)

end ConLecheX86.F2.Compose.Bridge
