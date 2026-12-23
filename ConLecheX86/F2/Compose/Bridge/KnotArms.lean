import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.View (WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView)
open ConLecheX86.Model.Layout (W_END)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.F2.Compose.Bridge.KnotArms

open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Model.Arms (liftC)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## 1. What the lift needs of the arms' view and of the outer areas -/

def OuterKeepCore (O : Outer L2) : Prop :=
  ∀ (S B : BitVec 64) (σ σ' : St L2) (o : O.O),
    (Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) →
      ∃ o' : O.O, O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o')

/-- **The knot's words and the fuel bound in the arms' view.** `rest`: the view's rest holds the knot's words at the
layout's limit and fuel and the plain tower, then the outer areas and the pure part; `rep`, `acc`, `fuel`, `hb`,
`mkP`: the pure part is the image's representation, its access facts under the region's, the fuel bound and the H
area's bound, and nothing else. -/
structure KnotView : Prop where
  rest : ∀ S B σ g, RestW O S B σ g =
    (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗ ⌜PureW O S B σ g⌝)
  rep : ∀ {S B σ g}, PureW O S B σ g → WholeRep L2 (fvW σ) g.w σ.rs
  acc : ∀ {S B σ g}, PureW O S B σ g → ConLecheX86.Prove.F9.IfaceWhole.AccW S B → WholeAcc S B g.w
  fuel : ∀ {S B σ g}, PureW O S B σ g → g.phi ≤ ConLecheX86.Prove.F7.fuelTop
  hb : ∀ {S B σ g}, PureW O S B σ g → 8192 + 4 * g.w.hs.length ≤ W_END
  zero : ∀ {S B σ g}, PureW O S B σ g → ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen
  mkP : ∀ {S B σ g}, WholeRep L2 (fvW σ) g.w σ.rs → (ConLecheX86.Prove.F9.IfaceWhole.AccW S B → WholeAcc S B g.w) →
    g.phi ≤ ConLecheX86.Prove.F7.fuelTop → 8192 + 4 * g.w.hs.length ≤ W_END →
    ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen → PureW O S B σ g

/-- **THE ONE LEMMA THAT READS THE VIEW'S SHAPE**. -/
theorem knotView : KnotView O where
  rest _ _ _ _ := rfl
  rep h := h.1
  acc h := h.2.1
  fuel h := h.2.2.1
  hb h := h.2.2.2.1
  zero h := h.2.2.2.2
  mkP h1 h2 h3 h4 h5 := ⟨h1, h2, h3, h4, h5⟩

open ConLecheX86.Compose.Bridge.KnotArms (ent_of_eq)

/-- **The arms' cells are the pure part, the knot's cells and words, and the frame** (DECL / BLOCK, the outer
areas). -/
theorem acells_split (hV : KnotView O) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    ACellsR (armsWhole O L) S B d σ g =
      (⌜PureW O S B σ g⌝ ∗ ((WholeCells S B g.w ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false) ∗
        (DeclCells S d ∗ O.cells S B σ g.o))) := by
  show DeclCells S d ∗ VW O S B σ g = _
  rw [v_whole O S B σ g, hV.rest S B σ g]
  ac_rfl

/-! ## 2. The knot's view at the whole view, and the call's ghost -/

/-- The knot's view at the whole view (the Views' `V.K7`). -/
abbrev KV (WL : WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (wholeKView WL)

/-- The whole image as the knot's image. -/
def toK (WL : WholeLaws L2) (w : WholeImg) : ConLecheX86.F2.Prove.F7.KImg (KV WL) :=
  ⟨w.img, w.tv, w.env, w.kept, w.hs⟩

/-- The knot's image as the whole image. -/
def ofK (WL : WholeLaws L2) (x : ConLecheX86.F2.Prove.F7.KImg (KV WL)) : WholeImg :=
  ⟨x.img, x.tv, x.env, x.kept, x.hs⟩

theorem kcells_toK (WL : WholeLaws L2) (S B : BitVec 64) (w : WholeImg) :
    ConLecheX86.F2.Prove.F7.KCells (KV WL) S B (toK WL w) = WholeCells S B w := rfl

theorem kcells_ofK (WL : WholeLaws L2) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg (KV WL)) :
    ConLecheX86.F2.Prove.F7.KCells (KV WL) S B x = WholeCells S B (ofK WL x) := rfl

/-- A call's ghost from its fields. -/
abbrev AY {α : Type} (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α) :
    AArgsR (armsWhole O L) α :=
  ⟨S, B, d, σ, g, lo, a⟩

/-- **The knot's ghost of an arms' call**: the layout's whole image, the core state, the boundary view, the fuel word,
the plain tower, the stack bottom, the limit word, the knot's arguments. -/
def ghost {α : Type} (WL : WholeLaws L2) (S B : BitVec 64) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α) :
    ConLecheX86.F2.Prove.F7.KArgs (KV WL) α :=
  ⟨S, B, fvW σ, toK WL g.w, σ.rs, g.phi, false, lo, g.lim, a⟩

/-- The state after a core call. -/
def stepS (σ : St L2) (c : RState) : St L2 := { σ with core := c }

/-- The layout after a knot call: its new image, the same limit word, the new fuel, the outer ghost `o'`. -/
def lay (WL : WholeLaws L2) (g : DG O) (x' : ConLecheX86.F2.Prove.F7.KImg (KV WL)) (φ' : Nat) (o' : O.O) : DG O :=
  ⟨ofK WL x', g.lim, φ', o'⟩

/-! ## 3. The lift of any knot entry -/

theorem grows_pure (WL : WholeLaws L2) (hV : KnotView O) {S B : BitVec 64} {σ : St L2} {g : DG O} {σ1 : RState}
    {x' : ConLecheX86.F2.Prove.F7.KImg (KV WL)} {φ' : Nat} {o' : O.O}
    (hP : PureW O S B σ g) (hrep' : ConLecheX86.F2.Prove.F7.KRep (KV WL) (fvW σ) x' σ1)
    (hgeo : ConLecheX86.F2.Prove.F7.KGeom (KV WL) (toK WL g.w) x') (hext : σ.rs.store.Ext σ1.store)
    (hφ' : φ' ≤ g.phi) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.rs.store σ1.store (toK WL g.w).img x'.img) (hog : O.grows σ g.o (stepS σ σ1) o') :
    GrowsW O σ g (stepS σ σ1) (lay O WL g x' φ' o') ∧ PureW O S B (stepS σ σ1) (lay O WL g x' φ' o') := by
  obtain ⟨hG, htg, hen, hhs, hkg⟩ := hgeo
  have hen' : x'.env = g.w.env := hen
  have hhs' : x'.hs = g.w.hs := hhs
  refine ⟨⟨hext, List.prefix_refl _, rfl, rfl, ?_, ?_, ?_, ?_, htg, hkg, hG.1, hhs', rfl, ?_, hog, hG.2.2,
        fireNewW_of_off_eq O (show x'.env.off = g.w.env.off from by rw [hen']), hext_pk⟩, ?_⟩
  · show ConLecheX86.Prove.Env.EnvGeom g.w.env x'.env
    rw [hen']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show g.w.env.et ≤ x'.env.et
    simp only [hen', Nat.le_refl]
  · intro j _
    show x'.env.ews.getD j 0#64 = g.w.env.ews.getD j 0#64
    rw [hen']
  · show g.w.env.off <+: x'.env.off
    simp only [hen', List.prefix_refl]
  · show (x'.env.off[g.w.env.off.length]?).getD x'.env.et = g.w.env.et
    rw [hen']
    simp
  · refine hV.mkP hrep' (fun hA' => ?_) (Nat.le_trans hφ' (hV.fuel hP)) ?_ ?_
    · obtain ⟨hsa, hta, hea, hka⟩ := hV.acc hP hA'
      refine ⟨ConLecheX86.Prove.Store.StoreAcc2.of_geom hsa hG.1 hG.2.2, WL.tGeom_acc htg hta, ?_,
        WL.keptGeom_acc hkg hka⟩
      show ConLecheX86.Prove.Env.EnvAcc x'.env
      rw [hen']
      exact hea
    · show 8192 + 4 * x'.hs.length ≤ W_END
      rw [hhs']
      exact hV.hb hP
    ·
      exact ConLecheX86.Prove.Store.TabsZeroOK2.of_geom (hV.zero hP) hG.2.2 htg.2.1 htg.2.2

/-- **The obligations of `Contract.Meets.refine`** from a knot entry to an arms' form, at one entry. -/
theorem lift_pre {α β α' : Type} (WL : WholeLaws L2) (hV : KnotView O) (hO : OuterKeepCore O)
    (R : RState → α → MachineData → Prop) (Q : β → RState → MachineData → Prop) (nk : Nat)
    (mk : α → EnvV → Bool → RM β)
    (asig : ASigR (armsWhole O L) α' β) (am : AArgsR (armsWhole O L) α' → Except Exit (β × DS (armsWhole O L).C))
    (ka : α' → α)
    (hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (t : MachineData),
      asig.regs (AY O L S B d σ g lo a) t → R σ.rs (ka a) t)
    (hneed : nk ≤ asig.need)
    (hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (v : β)
      (σ1 : RState), mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) →
        am (AY O L S B d σ g lo a) = .ok (v, stepS σ σ1))
    (hres : ∀ (σ : St L2) (v : β) (σ1 : RState) (x' : ConLecheX86.F2.Prove.F7.KImg (KV WL)) (s : MachineData),
      ConLecheX86.F2.Prove.F7.KRep (KV WL) (fvW σ) x' σ1 → Q v σ1 s → asig.res v (stepS σ σ1) s)
    (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α')
    (t : MachineData) (m : Mem 64) (R' : SepProp)
    (hargs : (amCR (armsWhole O L) asig am).args (AY O L S B d σ g lo a) t.noMem)
    (hacc : (amCR (armsWhole O L) asig am).acc (AY O L S B d σ g lo a) t.noMem)
    (hm : m ⊨ (amCR (armsWhole O L) asig am).pre (AY O L S B d σ g lo a) t.noMem ∗ R') :
    ∃ (x : ConLecheX86.F2.Prove.F7.KArgs (KV WL) α) (F : SepProp),
      ((amCR (armsWhole O L) asig am).pre (AY O L S B d σ g lo a) t.noMem ⊢
        (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).pre x t.noMem ∗ F) ∧
      (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).args x t.noMem ∧
      (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).acc x t.noMem ∧
      (∀ s, (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).post x t.noMem s ∗ F ⊢
        (amCR (armsWhole O L) asig am).post (AY O L S B d σ g lo a) t.noMem s) ∧
      (∀ s, (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).res x t.noMem s →
        (amCR (armsWhole O L) asig am).res (AY O L S B d σ g lo a) t.noMem s) ∧
      (∀ e s, (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).ends x t.noMem e s →
        (amCR (armsWhole O L) asig am).ends (AY O L S B d σ g lo a) t.noMem e s) := by
  obtain ⟨h14, h15, hrg, hlo, hnd⟩ := hargs
  obtain ⟨⟨hA, -⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWhole.AccW S B := hA
  have e : (amCR (armsWhole O L) asig am).pre (AY O L S B d σ g lo a) t.noMem ∗ R' =
      (⌜PureW O S B σ g⌝ ∗ ((WholeCells S B g.w ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false) ∗
        (DeclCells S d ∗ O.cells S B σ g.o))) ∗
        (memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ∗ R') := by
    show (ACellsR (armsWhole O L) S B d σ g ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ R' = _
    rw [acells_split O L hV]
    exact sepConj_assoc _ _ _
  rw [e] at hm
  have hP : PureW O S B σ g := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  refine ⟨ghost O WL S B σ g lo (ka a), DeclCells S d ∗ O.cells S B σ g.o, ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ h => h⟩
  ·
    show ACellsR (armsWhole O L) S B d σ g ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ⊢
      (ConLecheX86.F2.Prove.F7.KCells (KV WL) S B (toK WL g.w) ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ emp ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (DeclCells S d ∗ O.cells S B σ g.o)
    rw [acells_split O L hV, kcells_toK, emp_sepConj]
    refine entails_trans (ent_of_eq (sepConj_assoc _ _ _)) (pure_elim fun _ => ent_of_eq ?_)
    ac_rfl
  ·
    have hsl : lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ g.lim.toNat := hlo
    have hn : lo.toNat + nk ≤ t.noMem.regs.rsp.toBitVec.toNat := by
      have h2 : lo.toNat + asig.need ≤ t.noMem.regs.rsp.toBitVec.toNat := hnd
      omega
    exact ⟨h14, h15, hregs S B d σ g lo a t.noMem hrg, hV.rep hP, hV.fuel hP, hV.fuel hP, hsl, hn⟩
  ·
    obtain ⟨hsa, hta, hea, hka⟩ := hV.acc hP hA'
    exact ⟨⟨hsa, hta, hea, (RdOK.of_wr hA'.1).sub 8192 _ (hV.hb hP), hka⟩, trivial, hSA⟩
  ·
    intro s
    show (∃∗ v : β, ∃∗ σ1 : RState, ∃∗ x' : ConLecheX86.F2.Prove.F7.KImg (KV WL), ∃∗ φ' : Nat,
        ⌜mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) ∧ Q v σ1 s ∧
          ConLecheX86.F2.Prove.F7.KRep (KV WL) (fvW σ) x' σ1 ∧
          ConLecheX86.F2.Prove.F7.KGeom (KV WL) (toK WL g.w) x' ∧
          σ.rs.store.Ext σ1.store ∧ φ' ≤ g.phi ∧ ConLecheX86.F2.Prove.F7.KPadsKept σ.rs.store σ1.store (toK WL g.w).img x'.img⌝ ∗
        (ConLecheX86.F2.Prove.F7.KCells (KV WL) S B x' ∗ ConLecheX86.Prove.F7.KnotWords S g.lim φ' false ∗ emp ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))) ∗ (DeclCells S d ∗ O.cells S B σ g.o) ⊢
      ∃∗ v : β, ∃∗ p : DS (armsWhole O L).C × (armsWhole O L).G,
        ⌜am (AY O L S B d σ g lo a) = .ok (v, p.1) ∧ asig.res v p.1 s ∧ (armsWhole O L).Grows σ g p.1 p.2⌝ ∗
          (ACellsR (armsWhole O L) S B d p.1 p.2 ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))
    refine entails_trans (ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun v => ?_)
    refine entails_trans (ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun σ1 => ?_)
    refine entails_trans (ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun x' => ?_)
    refine entails_trans (ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun φ' => ?_)
    refine entails_trans (ent_of_eq (sepConj_assoc _ _ _)) (pure_elim fun hp => ?_)
    obtain ⟨hrun, hq, hrep', hgeo, hext, hφ', hext_pk⟩ := hp
    obtain ⟨o', hog, hoc⟩ := hO S B σ (stepS σ σ1) g.o ⟨hext, rfl, rfl, rfl⟩
    obtain ⟨hgrows, hPure⟩ := grows_pure O WL hV hP hrep' hgeo hext hφ' hext_pk hog
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_
      (sepExists_intro ((stepS σ σ1, lay O WL g x' φ' o') : DS (armsWhole O L).C × (armsWhole O L).G))
    refine entails_trans ?_ (pure_intro ⟨hmodel S B d σ g lo a v σ1 hrun, hres σ v σ1 x' s hrep' hq, hgrows⟩)
    show _ ⊢ ACellsR (armsWhole O L) S B d (stepS σ σ1) (lay O WL g x' φ' o') ∗
      memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)
    rw [acells_split O L hV]
    refine entails_trans ?_ (ent_of_eq (sepConj_assoc _ _ _).symm)
    refine entails_trans ?_ (pure_intro hPure)
    have e1 : (ConLecheX86.F2.Prove.F7.KCells (KV WL) S B x' ∗ ConLecheX86.Prove.F7.KnotWords S g.lim φ' false ∗
        emp ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (DeclCells S d ∗ O.cells S B σ g.o) =
        ((WholeCells S B (ofK WL x') ∗ ConLecheX86.Prove.F7.KnotWords S g.lim φ' false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o)) ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) := by
      rw [kcells_ofK, emp_sepConj]
      ac_rfl
    rw [e1]
    exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right hoc))

/-- **THE LIFT of a knot entry to an arms' form** at `armsWhole O L`: wherever the code at the label meets the knot
entry at the whole view, rank `fuelTop`, it meets the arms' form, given the view's knot words (`hV`), the outer
areas' keep (`hO`) and the four per-entry facts (registers, need, model, answer). -/
theorem lift {α β α' : Type} (WL : WholeLaws L2) (hV : KnotView O) (hO : OuterKeepCore O)
    (R : RState → α → MachineData → Prop) (Q : β → RState → MachineData → Prop) (nk : Nat)
    (mk : α → EnvV → Bool → RM β)
    (asig : ASigR (armsWhole O L) α' β) (am : AArgsR (armsWhole O L) α' → Except Exit (β × DS (armsWhole O L).C))
    (ka : α' → α)
    (hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (t : MachineData),
      asig.regs (AY O L S B d σ g lo a) t → R σ.rs (ka a) t)
    (hneed : nk ≤ asig.need)
    (hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (v : β)
      (σ1 : RState), mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) →
        am (AY O L S B d σ g lo a) = .ok (v, stepS σ σ1))
    (hres : ∀ (σ : St L2) (v : β) (σ1 : RState) (x' : ConLecheX86.F2.Prove.F7.KImg (KV WL)) (s : MachineData),
      ConLecheX86.F2.Prove.F7.KRep (KV WL) (fvW σ) x' σ1 → Q v σ1 s → asig.res v (stepS σ σ1) s)
    (h : (ConLecheX86.F2.Prove.F7.rmC (KV WL) { regs := R, res := Q, need := nk } mk
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (amCR (armsWhole O L) asig am).Meets 0 l :=
  Contract.Meets.refine h fun y t m R' hargs hacc hm =>
    lift_pre O L WL hV hO R Q nk mk asig am ka hregs hneed hmodel hres y.S y.B y.d y.σ y.g y.lo y.a t m R'
      hargs hacc hm

/-! ## 4. `infer` -/

/-- The knot's model of `infer` (the slot `rsi` picks, here the `infer` slot), at the knot of the arms' core
`CW L2 = knotCoreF2 L2 (knotBodiesF2 L2)`: `theKnot L2 (knotBodiesF2 L2)`, the Views' `V.Knot`. -/
noncomputable def inferM (L2 : Lim2) (x : ConLecheX86.Prove.F7.HFD) (fe : EnvV) (e : Bool) : RM Handle :=
  if x.f then (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe ConLecheX86.Prove.F7.fuelTop e).inferIO x.d x.i
  else (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe ConLecheX86.Prove.F7.fuelTop e).infer x.d x.i

end

end ConLecheX86.F2.Compose.Bridge.KnotArms
