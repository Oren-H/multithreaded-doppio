import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

section
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2) (M : LMap)

structure KnotViewM : Prop where
  rest : ∀ S B σ g, ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW O M S B σ g =
    (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗
      ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝)
  rep : ∀ {S B σ g}, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs
  acc : ∀ {S B σ g}, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w
  fuel : ∀ {S B σ g}, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    g.phi ≤ ConLecheX86.Prove.F7.fuelTop
  hb : ∀ {S B σ g}, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    8192 + 4 * g.w.hs.length ≤ M.endB
  zero : ∀ {S B σ g}, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen
  closed : ∀ {S B σ g}, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g → σ.rs.store.ctx = []
  mkP : ∀ {S B σ g}, ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs →
    (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w) →
    g.phi ≤ ConLecheX86.Prove.F7.fuelTop → 8192 + 4 * g.w.hs.length ≤ M.endB →
    ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen → σ.rs.store.ctx = [] →
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g

theorem knotViewM : KnotViewM O M where
  rest _ _ _ _ := rfl
  rep h := h.1
  acc h := h.2.1
  fuel h := h.2.2.1
  hb h := h.2.2.2.1
  zero h := h.2.2.2.2.1
  closed h := h.2.2.2.2.2
  mkP h1 h2 h3 h4 h5 h6 := ⟨h1, h2, h3, h4, h5, h6⟩

end

section
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2) (M : LMap)

variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- The arms' form of `ensure_sort` at the view over the map. -/
noncomputable abbrev TCM : Contract (ConLecheX86.F2.Prove.F9.Arms.AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) Handle) :=
  ConLecheX86.F2.Prove.F9.Arms.ensureSortCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)

/-- A call's ghost from its fields, over the map. -/
abbrev AYM (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Handle) :
    ConLecheX86.F2.Prove.F9.Arms.AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) Handle :=
  ⟨S, B, d, σ, g, lo, a⟩

theorem acells_splitM (hV : KnotViewM O M) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    ConLecheX86.F2.Prove.F9.Arms.ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B d σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
            ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o))) := by
  show DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g = _
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole O M S B σ g, hV.rest S B σ g]
  ac_rfl

/-- The knot's view at the whole view **over the map**. -/
abbrev KVM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL)

/-- The whole image as the knot's image, over the map. -/
def toKM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (w : ConLecheX86.F2.Prove.View.WholeImg) :
    ConLecheX86.F2.Prove.F7.KImg (KVM M WL) :=
  ⟨w.img, w.tv, w.env, w.kept, w.hs⟩

/-- The knot's image as the whole image, over the map. -/
def ofKM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (x : ConLecheX86.F2.Prove.F7.KImg (KVM M WL)) :
    ConLecheX86.F2.Prove.View.WholeImg :=
  ⟨x.img, x.tv, x.env, x.kept, x.hs⟩

theorem kcells_toKM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B : BitVec 64)
    (w : ConLecheX86.F2.Prove.View.WholeImg) :
    ConLecheX86.F2.Prove.F7.KCells (KVM M WL) S B (toKM M WL w) =
      ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B w := rfl

theorem kcells_ofKM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (KVM M WL)) :
    ConLecheX86.F2.Prove.F7.KCells (KVM M WL) S B x =
      ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B (ofKM M WL x) := rfl

noncomputable abbrev NCM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (KVM M WL) ConLecheX86.Prove.F7.HD) :=
  ConLecheX86.F2.Prove.F9.ESort.ensureSortC (KVM M WL)
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) ConLecheX86.Prove.F7.fuelTop

/-- **The knot's ghost of an arms' call**, over the map. -/
def ghostK (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B : BitVec 64) (σ : St L2) (g : DG O)
    (lo : BitVec 64) (a : Handle) : ConLecheX86.F2.Prove.F7.KArgs (KVM M WL) ConLecheX86.Prove.F7.HD :=
  ⟨S, B, fvW σ, toKM M WL g.w, σ.rs, g.phi, false, lo, g.lim, ⟨a, 0⟩⟩

/-- The layout after a knot call, over the map. -/
def layM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (g : DG O) (x' : ConLecheX86.F2.Prove.F7.KImg (KVM M WL))
    (φ' : Nat) (o' : O.O) : DG O :=
  ⟨ofKM M WL x', g.lim, φ', o'⟩

set_option maxRecDepth 8192 in
theorem es_preM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) (hV : KnotViewM O M)
    (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O)
    (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Handle)
    (t : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (TCM O M L).args (AYM O M L S B d σ g lo a) t.noMem)
    (hacc : (TCM O M L).acc (AYM O M L S B d σ g lo a) t.noMem)
    (hm : m ⊨ (TCM O M L).pre (AYM O M L S B d σ g lo a) t.noMem ∗ R) :
    ∃ (x : ConLecheX86.F2.Prove.F7.KArgs (KVM M WL) ConLecheX86.Prove.F7.HD) (F : SepProp),
      ((TCM O M L).pre (AYM O M L S B d σ g lo a) t.noMem ⊢
        (NCM M WL).pre x t.noMem ∗ F) ∧
      (NCM M WL).args x t.noMem ∧
      (NCM M WL).acc x t.noMem ∧
      (∀ s, (NCM M WL).post x t.noMem s ∗ F ⊢
        (TCM O M L).post (AYM O M L S B d σ g lo a) t.noMem s) ∧
      (∀ s, (NCM M WL).res x t.noMem s →
        (TCM O M L).res (AYM O M L S B d σ g lo a) t.noMem s) ∧
      (∀ e s, (NCM M WL).ends x t.noMem e s →
        (TCM O M L).ends (AYM O M L S B d σ g lo a) t.noMem e s) := by
  obtain ⟨h14, h15, ⟨hdi, hsi, hle⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, -⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B := hA
  have e : (TCM O M L).pre (AYM O M L S B d σ g lo a) t.noMem ∗ R =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
            ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o))) ∗
        (memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ∗ R) := by
    show (ConLecheX86.F2.Prove.F9.Arms.ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B d σ g ∗
      memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ R = _
    rw [acells_splitM O M L hV]
    exact sepConj_assoc _ _ _
  rw [e] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  refine ⟨ghostK O M WL S B σ g lo a,
    DeclCells S d ∗ O.cells S B σ g.o, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · show ConLecheX86.F2.Prove.F9.Arms.ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B d σ g ∗
      memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ⊢
      (ConLecheX86.F2.Prove.F7.KCells (KVM M WL) S B
          (toKM M WL g.w) ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ emp ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (DeclCells S d ∗ O.cells S B σ g.o)
    rw [acells_splitM O M L hV, kcells_toKM, emp_sepConj]
    refine entails_trans
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepConj_assoc _ _ _))
      (pure_elim fun _ => ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq ?_)
    ac_rfl
  · have hs0 : t.noMem.regs.rsi.toBitVec.toNat = 0 := by rw [hsi] <;> rfl
    obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp hle.2
    obtain ⟨v0, hv0, -⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeE hev
    have hv0' : σ.rs.store.viewE? a = some v0 := hv0
    have hLE : ConLecheX86.Prove.F7.LiveE σ.rs.store a := by
      show (σ.rs.store.viewE? a).isSome = true
      rw [hv0'] <;> rfl
    have hsl : lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ g.lim.toNat := hlo
    have hn16 : lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat := by
      have h1 : ConLecheX86.F2.Prove.F9.Arms.calleeNeed = 2048 := rfl
      have h2 : lo.toNat + ConLecheX86.F2.Prove.F9.Arms.calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
      omega
    exact ⟨h14, h15, ⟨hdi, hs0, hLE⟩, hV.rep hP, hV.fuel hP, hV.fuel hP, hsl, hn16⟩
  · obtain ⟨hsa, hta, hea, hka⟩ := hV.acc hP hA'
    exact ⟨⟨hsa, hta, hea, hA'.1.1.sub 8192 _ (hV.hb hP), hka⟩, trivial, hSA⟩
  · intro s
    show (∃∗ v : Handle, ∃∗ σ1 : RState, ∃∗ x' : ConLecheX86.F2.Prove.F7.KImg (KVM M WL), ∃∗ φ' : Nat,
        ⌜ensureSortH (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
              ConLecheX86.Prove.F7.fuelTop false) 0 a σ.rs =
            .ok (v, σ1) ∧ ConLecheX86.Prove.F9.ESort.resL v σ1 s ∧
          ConLecheX86.F2.Prove.F7.KRep (KVM M WL) (fvW σ) x' σ1 ∧
          ConLecheX86.F2.Prove.F7.KGeom (KVM M WL) (toKM M WL g.w) x' ∧
          σ.rs.store.Ext σ1.store ∧ φ' ≤ g.phi ∧ ConLecheX86.F2.Prove.F7.KPadsKept σ.rs.store σ1.store (toKM M WL g.w).img x'.img⌝ ∗
        (ConLecheX86.F2.Prove.F7.KCells (KVM M WL) S B x' ∗
          ConLecheX86.Prove.F7.KnotWords S g.lim φ' false ∗ emp ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))) ∗ (DeclCells S d ∗ O.cells S B σ g.o) ⊢
      ∃∗ v : Handle, ∃∗ p : DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C ×
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G,
        ⌜liftC (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C
              ((ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C.ensureSort
                (ConLecheX86.F2.Prove.F9.Arms.fvxR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
                  (AYM O M L S B d σ g lo a)) 0 a)
            σ = .ok (v, p.1) ∧
          ConLecheX86.F2.Prove.F9.Arms.resHLR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) v p.1 s ∧
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).Grows σ g p.1 p.2⌝ ∗
          (ConLecheX86.F2.Prove.F9.Arms.ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B d p.1 p.2 ∗
            memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))
    refine entails_trans
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun v => ?_)
    refine entails_trans
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun σ1 => ?_)
    refine entails_trans
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun x' => ?_)
    refine entails_trans
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun φ' => ?_)
    refine entails_trans
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepConj_assoc _ _ _))
      (pure_elim fun hp => ?_)
    obtain ⟨hrun, ⟨hrax, hLL⟩, hrep', ⟨hG, htg, hen, hhs, hkg⟩, hext, hφ', hext_pk⟩ := hp
    have hen' : x'.env = g.w.env := hen
    have hhs' : x'.hs = g.w.hs := hhs
    obtain ⟨o', hog, hoc⟩ := hO S B σ (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1) g.o
      ⟨hext, rfl, rfl, rfl⟩
    have hK : (CW L2).ensureSort (fvW σ) 0 a σ.core = .ok (v, σ1) :=
      ConLecheX86.Compose.Bridge.B13.ensureSortK_of_H hrun
    have hM : liftC (CW L2) ((CW L2).ensureSort (fvW σ) 0 a) σ
        = .ok (v, ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1) := by
      simp only [liftC, hK] <;> rfl
    obtain ⟨w, hw⟩ : ∃ w, σ1.store.viewL? v = some w := Option.isSome_iff_exists.mp hLL
    have hn : σ1.store.node? v = some (.l w) := ConLecheX86.Link.node?_of_viewL hw
    obtain ⟨-, hwl, hlen⟩ := ConLecheX86.F2.Prove.F10.B3.rd_live hrep'.1.wf hrep'.1.arena hn
    have hlt : v < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.words_pos (.l w))) hwl) hlen
    have hlive : LiveW (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1) v := by
      refine ⟨?_, hlt⟩
      show (σ1.store.node? v).isSome = true
      rw [hn] <;> rfl
    have hdl : (σ1.store.decodeL v).isSome = true := ConLecheX86.Link.decodeL_isSome_of_view hrep'.1.wf hw
    have hgrows : GrowsW O σ g (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1)
        (layM O M WL g x' φ' o') := by
      refine ⟨hext, List.prefix_refl _, rfl, rfl, ?_, ?_, ?_, ?_, htg, hkg, hG.1, hhs', rfl, ?_, hog, hG.2.2,
        fireNewW_of_off_eq O (show x'.env.off = g.w.env.off from by rw [hen']), hext_pk⟩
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
    have hPure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B
        (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1)
        (layM O M WL g x' φ' o') := by
      obtain ⟨hsa, hta, hea, hka⟩ := hV.acc hP hA'
      have hrepM : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2
          (fvW (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1))
          (layM O M WL g x' φ' o').w
          (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1).rs := hrep'
      have haccM : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
          ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B (layM O M WL g x' φ' o').w := by
        intro _
        refine ⟨ConLecheX86.Prove.Store.StoreAcc2.of_geom hsa hG.1 hG.2.2.1 hG.2.2.2, WL.tGeom_acc htg hta, ?_,
          ConLecheX86.F2.Prove.View.WholeM.keptGeom_accM M hkg hka⟩
        show ConLecheX86.Prove.Env.EnvAcc x'.env
        rw [hen']
        exact hea
      have hfuelM : (layM O M WL g x' φ' o').phi ≤ ConLecheX86.Prove.F7.fuelTop :=
        Nat.le_trans hφ' (hV.fuel hP)
      have hhsM : 8192 + 4 * (layM O M WL g x' φ' o').w.hs.length ≤ M.endB := by
        show 8192 + 4 * x'.hs.length ≤ M.endB
        rw [hhs']
        exact hV.hb hP
      have hzM : ConLecheX86.Prove.Store.TabsZeroOK2 (layM O M WL g x' φ' o').w.img
          (layM O M WL g x' φ' o').w.tv.gen :=
        ConLecheX86.F2.Prove.F9.IfaceWhole.tabsZeroOK_growsW O hgrows (hV.zero hP)
      exact hV.mkP hrepM haccM hfuelM hhsM hzM (hext.ctx.trans (hV.closed hP))
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_
      (sepExists_intro ((ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1,
        layM O M WL g x' φ' o') :
          DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C ×
            (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ⟨hM, ⟨hrax, hlive, hdl⟩, hgrows⟩)
    show _ ⊢ ConLecheX86.F2.Prove.F9.Arms.ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B d
        (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.stepS σ σ1)
        (layM O M WL g x' φ' o') ∗
      memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)
    rw [acells_splitM O M L hV]
    refine entails_trans ?_
      (ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort.ent_of_eq (sepConj_assoc _ _ _).symm)
    refine entails_trans ?_ (pure_intro hPure)
    have e1 : (ConLecheX86.F2.Prove.F7.KCells (KVM M WL) S B x' ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim φ' false ∗ emp ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (DeclCells S d ∗ O.cells S B σ g.o) =
        ((ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B (ofKM M WL x') ∗
            ConLecheX86.Prove.F7.KnotWords S g.lim φ' false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o)) ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) := by
      rw [kcells_ofKM, emp_sepConj]
      ac_rfl
    rw [e1]
    exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right hoc))

end

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM
