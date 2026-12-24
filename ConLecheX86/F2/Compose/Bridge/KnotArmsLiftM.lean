import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG GrowsW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (sat_pure_ofW)
open ConLecheX86.F2.Prove.View (WholeImg WholeLaws)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsM

open ConLecheX86.F2.Prove.F9.Arms (ACells ACellsR AArgs AArgsR ASig ASigR amC amCR)
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-! ## 1. The one lemma that reads the view's shape, at the map -/

theorem knotViewM (M : LMap) : KnotView O M where
  rest _ _ _ _ := rfl
  rep h := h.1
  acc h := h.2.1
  fuel h := h.2.2.1
  hb h := h.2.2.2.1
  zero h := h.2.2.2.2.1
  closed h := h.2.2.2.2.2
  mkP h1 h2 h3 h4 h5 h6 := ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## 2. The arms' cells at the map, split -/

theorem acells_splitM (M : LMap) (hV : KnotView O M) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    ACellsR (armsWhole M O L) S B d σ g =
      (⌜F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((F2.Prove.View.WholeM.WholeCells M S B g.w ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o))) := by
  show DeclCells S d ∗ F2.Prove.F9.IfaceWholeM.VW O M S B σ g = _
  rw [F2.Prove.F9.IfaceWholeM.v_whole O M S B σ g, hV.rest S B σ g]
  ac_rfl

/-! ## 3. The knot's cells of a mapped whole image -/

theorem kcells_toKM (M : LMap) (WL : WholeLaws L2) (S B : BitVec 64) (w : F2.Prove.View.WholeImg) :
    F2.Prove.F7.KCells (KV M WL) S B (toK M WL w) = F2.Prove.View.WholeM.WholeCells M S B w := rfl

theorem kcells_ofKM (M : LMap) (WL : WholeLaws L2) (S B : BitVec 64)
    (x : F2.Prove.F7.KImg (KV M WL)) :
    F2.Prove.F7.KCells (KV M WL) S B x = F2.Prove.View.WholeM.WholeCells M S B (ofK M WL x) := rfl

/-! ## 4. The ghosts of an arms' call at the map -/

/-- A call's ghost from its fields, at the map. -/
abbrev AYM {α : Type} (M : LMap) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α) :
    AArgsR (armsWhole M O L) α :=
  ⟨S, B, d, σ, g, lo, a⟩

/-- **The knot's ghost of an arms' call, at the map**: the layout's whole image at the map's knot view, the core
state, the boundary view, the fuel word, the plain tower, the stack bottom, the limit word, the knot's
arguments. -/
def ghostM {α : Type} (M : LMap) (WL : WholeLaws L2) (S B : BitVec 64) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : α) : F2.Prove.F7.KArgs (KV M WL) α :=
  ⟨S, B, fvW σ, toK M WL g.w, σ.rs, g.phi, false, lo, g.lim, a⟩

/-! ## 5. The obligations of the refinement, at the map -/

set_option maxRecDepth 8192 in
theorem lift_preM {α β α' : Type} (M : LMap) (WL : WholeLaws L2) (hV : KnotView O M)
    (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (R : RState → α → MachineData → Prop) (Q : β → RState → MachineData → Prop) (nk : Nat)
    (mk : α → EnvV → Bool → RM β)
    (asig : ASigR (armsWhole M O L) α' β)
    (am : AArgsR (armsWhole M O L) α' → Except Exit (β × DS (armsWhole M O L).C))
    (ka : α' → α)
    (hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (t : MachineData),
      asig.regs (AYM O L M S B d σ g lo a) t → R σ.rs (ka a) t)
    (hneed : nk ≤ asig.need)
    (hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (v : β)
      (σ1 : RState), mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) →
        am (AYM O L M S B d σ g lo a) = .ok (v, stepS σ σ1))
    (hres : ∀ (σ : St L2) (v : β) (σ1 : RState) (x' : F2.Prove.F7.KImg (KV M WL)) (s : MachineData),
      F2.Prove.F7.KRep (KV M WL) (fvW σ) x' σ1 → Q v σ1 s → asig.res v (stepS σ σ1) s)
    (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α')
    (t : MachineData) (m : Mem 64) (R' : SepProp)
    (hargs : (amCR (armsWhole M O L) asig am).args (AYM O L M S B d σ g lo a) t.noMem)
    (hacc : (amCR (armsWhole M O L) asig am).acc (AYM O L M S B d σ g lo a) t.noMem)
    (hm : m ⊨ (amCR (armsWhole M O L) asig am).pre (AYM O L M S B d σ g lo a) t.noMem ∗ R') :
    ∃ (x : F2.Prove.F7.KArgs (KV M WL) α) (F : SepProp),
      ((amCR (armsWhole M O L) asig am).pre (AYM O L M S B d σ g lo a) t.noMem ⊢
        (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).pre x t.noMem ∗ F) ∧
      (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).args x t.noMem ∧
      (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).acc x t.noMem ∧
      (∀ s, (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).post x t.noMem s ∗ F ⊢
        (amCR (armsWhole M O L) asig am).post (AYM O L M S B d σ g lo a) t.noMem s) ∧
      (∀ s, (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).res x t.noMem s →
        (amCR (armsWhole M O L) asig am).res (AYM O L M S B d σ g lo a) t.noMem s) ∧
      (∀ e s, (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
          ConLecheX86.Prove.F7.fuelTop).ends x t.noMem e s →
        (amCR (armsWhole M O L) asig am).ends (AYM O L M S B d σ g lo a) t.noMem e s) := by
  obtain ⟨h14, h15, hrg, hlo, hnd⟩ := hargs
  obtain ⟨⟨hA, -⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B := hA
  have e : (amCR (armsWhole M O L) asig am).pre (AYM O L M S B d σ g lo a) t.noMem ∗ R' =
      (⌜F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((F2.Prove.View.WholeM.WholeCells M S B g.w ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o))) ∗
        (memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ∗ R') := by
    show (ACellsR (armsWhole M O L) S B d σ g ∗
      memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ R' = _
    rw [acells_splitM O L M hV]
    exact sepConj_assoc _ _ _
  rw [e] at hm
  have hP : F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := sat_pure_ofW hm
  refine ⟨ghostM O M WL S B σ g lo (ka a), DeclCells S d ∗ O.cells S B σ g.o, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show ACellsR (armsWhole M O L) S B d σ g ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ⊢
      (F2.Prove.F7.KCells (KV M WL) S B (toK M WL g.w) ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ emp ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (DeclCells S d ∗ O.cells S B σ g.o)
    rw [acells_splitM O L M hV, kcells_toKM, emp_sepConj]
    refine entails_trans (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepConj_assoc _ _ _))
      (pure_elim fun _ => ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq ?_)
    ac_rfl
  ·
    have hsl : lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ g.lim.toNat := hlo
    have hn : lo.toNat + nk ≤ t.noMem.regs.rsp.toBitVec.toNat := by
      have h2 : lo.toNat + asig.need ≤ t.noMem.regs.rsp.toBitVec.toNat := hnd
      omega
    exact ⟨h14, h15, hregs S B d σ g lo a t.noMem hrg, hV.rep hP, hV.fuel hP, hV.fuel hP, hsl, hn⟩
  ·
    obtain ⟨hsa, hta, hea, hka⟩ := hV.acc hP hA'
    exact ⟨⟨hsa, hta, hea, hA'.1.1.sub 8192 _ (hV.hb hP), hka⟩, trivial, hSA⟩
  ·
    intro s
    show (∃∗ v : β, ∃∗ σ1 : RState, ∃∗ x' : F2.Prove.F7.KImg (KV M WL), ∃∗ φ' : Nat,
        ⌜mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) ∧ Q v σ1 s ∧
          F2.Prove.F7.KRep (KV M WL) (fvW σ) x' σ1 ∧
          F2.Prove.F7.KGeom (KV M WL) (toK M WL g.w) x' ∧
          σ.rs.store.Ext σ1.store ∧ φ' ≤ g.phi ∧
          F2.Prove.F7.KPadsKept σ.rs.store σ1.store (toK M WL g.w).img x'.img⌝ ∗
        (F2.Prove.F7.KCells (KV M WL) S B x' ∗
          ConLecheX86.Prove.F7.KnotWords S g.lim φ' false ∗ emp ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))) ∗ (DeclCells S d ∗ O.cells S B σ g.o) ⊢
      ∃∗ v : β, ∃∗ p : DS (armsWhole M O L).C × (armsWhole M O L).G,
        ⌜am (AYM O L M S B d σ g lo a) = .ok (v, p.1) ∧ asig.res v p.1 s ∧
            (armsWhole M O L).Grows σ g p.1 p.2⌝ ∗
          (ACellsR (armsWhole M O L) S B d p.1 p.2 ∗
            memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))
    refine entails_trans (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun v => ?_)
    refine entails_trans (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun σ1 => ?_)
    refine entails_trans (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun x' => ?_)
    refine entails_trans (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepExists_sepConj _ _))
      (sepExists_elim fun φ' => ?_)
    refine entails_trans (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepConj_assoc _ _ _))
      (pure_elim fun hp => ?_)
    obtain ⟨hrun, hq, hrep', hgeo, hext, hφ', hext_pk⟩ := hp
    obtain ⟨o', hog, hoc⟩ := hO S B σ (stepS σ σ1) g.o ⟨hext, rfl, rfl, rfl⟩
    obtain ⟨hgrows, hPure⟩ := grows_pure O M WL hV hP hrep' hgeo hext hφ' hext_pk hog
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_
      (sepExists_intro ((stepS σ σ1, lay O M WL g x' φ' o') :
        DS (armsWhole M O L).C × (armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ⟨hmodel S B d σ g lo a v σ1 hrun, hres σ v σ1 x' s hrep' hq, hgrows⟩)
    show _ ⊢ ACellsR (armsWhole M O L) S B d (stepS σ σ1) (lay O M WL g x' φ' o') ∗
      memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)
    rw [acells_splitM O L M hV]
    refine entails_trans ?_ (ConLecheX86.Compose.Bridge.KnotArms.ent_of_eq (sepConj_assoc _ _ _).symm)
    refine entails_trans ?_ (pure_intro hPure)
    have e1 : (F2.Prove.F7.KCells (KV M WL) S B x' ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim φ' false ∗ emp ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (DeclCells S d ∗ O.cells S B σ g.o) =
        ((F2.Prove.View.WholeM.WholeCells M S B (ofK M WL x') ∗ ConLecheX86.Prove.F7.KnotWords S g.lim φ' false) ∗
          (DeclCells S d ∗ O.cells S B σ g.o)) ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) := by
      rw [kcells_ofKM, emp_sepConj]
      ac_rfl
    rw [e1]
    exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right hoc))

/-! ## 6. The lift of any knot entry, at the map -/

theorem liftM {α β α' : Type} {l : Int64} (M : LMap) (WL : WholeLaws L2) (hV : KnotView O M)
    (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (R : RState → α → MachineData → Prop) (Q : β → RState → MachineData → Prop) (nk : Nat)
    (mk : α → EnvV → Bool → RM β)
    (asig : ASigR (armsWhole M O L) α' β)
    (am : AArgsR (armsWhole M O L) α' → Except Exit (β × DS (armsWhole M O L).C))
    (ka : α' → α)
    (hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (t : MachineData),
      asig.regs (AYM O L M S B d σ g lo a) t → R σ.rs (ka a) t)
    (hneed : nk ≤ asig.need)
    (hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (v : β)
      (σ1 : RState), mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) →
        am (AYM O L M S B d σ g lo a) = .ok (v, stepS σ σ1))
    (hres : ∀ (σ : St L2) (v : β) (σ1 : RState) (x' : F2.Prove.F7.KImg (KV M WL)) (s : MachineData),
      F2.Prove.F7.KRep (KV M WL) (fvW σ) x' σ1 → Q v σ1 s → asig.res v (stepS σ σ1) s)
    (h : (F2.Prove.F7.rmC (KV M WL) { regs := R, res := Q, need := nk } mk
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (amCR (armsWhole M O L) asig am).Meets 0 l :=
  Contract.Meets.refine h fun y t m R' hargs hacc hm =>
    lift_preM O L M WL hV hO R Q nk mk asig am ka hregs hneed hmodel hres y.S y.B y.d y.σ y.g y.lo y.a t m R'
      hargs hacc hm

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsM
