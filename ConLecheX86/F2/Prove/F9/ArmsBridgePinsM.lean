import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
import ConLecheX86.F2.Prove.F9.ArmsBridgePins
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG GrowsW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (sat_pure_ofW)
open ConLecheX86.F2.Prove.View (WholeImg)
open ConLecheX86.Prove.Store (StoreCells2 StoreAcc2 StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt quotCode)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.F9.Arms.BridgePins (meets_refine_res bp_ent_of_eq envOKV_ofT ghostP PC
  declCells_block lacc_of quotCode_slot)
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)

namespace ConLecheX86.F2.Prove.F9.Arms.BridgePinsM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

section View
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- **The H area stands for THE pinned table** at every state the whole view over the map lays out. -/
def HPins : Prop :=
  ∀ (σ : St L2) (w : WholeImg), ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) w σ.rs →
    ConLecheX86.Prove.F9.Pin.PinsOK σ.rs.store w.hs

def frameV (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

/-- DECL / BLOCK and the rest of the view, over the map. -/
def frameW (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) : SepProp :=
  DeclCells S d ∗ frameV M O S B σ g

/-- **The arms' cells are the pure part, the checks' cells and the frame**, over the map. -/
theorem acells_split (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    ACellsR (armsWhole M O L) S B d σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗ (PC O S B g g.phi ∗ frameW M O S B d σ g)) := by
  show DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g = _
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole O M S B σ g]
  show DeclCells S d ∗ ((StoreCells2 B S g.w.img ∗ ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ EnvCells S g.w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept) ∗
      ((((S + 56#64) ↦₆₄ g.lim) ∗ ConLecheX86.Prove.Env.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false) ∗
        O.cells S B σ g.o ∗ ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝)) =
    (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗ ((StoreCells2 B S g.w.img ∗ EnvCells S g.w.env ∗
      ConLecheX86.Prove.Env.FuelCell S g.phi ∗
      ((S + 56#64) ↦₆₄ g.lim) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs) ∗
      (DeclCells S d ∗ (ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
        ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o))))
  rw [WholeRead.words32_eq]
  ac_rfl

/-- The arms' form of a 0/1 check with registers `rg` and model `mA`, over the map. -/
noncomputable abbrev armsForm {β : Type} (rg : AArgsR (armsWhole M O L) β → MachineData → Prop)
    (mA : AArgsR (armsWhole M O L) β → Except Exit (Bool × DS (armsWhole M O L).C)) :
    Contract (AArgsR (armsWhole M O L) β) :=
  amCR (armsWhole M O L) { regs := rg, res := resZ, need := calleeNeed } mA

/-- A call's ghost from its fields, over the map. -/
noncomputable abbrev AY {β : Type} (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (b0 : β) :
    AArgsR (armsWhole M O L) β :=
  ⟨S, B, d, σ, g, lo, b0⟩

/-- **What a call of the arms' form hands the check**, over the map. -/
def GhostOK {α β : Type} (sig : PinsB.PSig α) (mN : PinsB.PArgs → α → Option Bool)
    (rg : AArgsR (armsWhole M O L) β → MachineData → Prop)
    (mA : AArgsR (armsWhole M O L) β → Except Exit (Bool × DS (armsWhole M O L).C)) : Prop :=
  ∀ (y : AArgsR (armsWhole M O L) β) (t : MachineData) (env : Env), rg y t →
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g →
    ∃ (a : α) (Rx : SepProp), sig.regs (ghostP O y.S y.B y.σ y.g y.lo env) a t ∧
      DeclCells y.S y.d = (sig.xcells a ∗ Rx) ∧ (DeclAcc y.S y.d → sig.xacc a) ∧
      mA y = pureChk (mN (ghostP O y.S y.B y.σ y.g y.lo env) a) y.σ

/-- The refinement obligations at one entry, over the map. -/
theorem pc_pre {α β : Type} (sig : PinsB.PSig α) (mN : PinsB.PArgs → α → Option Bool)
    (rg : AArgsR (armsWhole M O L) β → MachineData → Prop)
    (mA : AArgsR (armsWhole M O L) β → Except Exit (Bool × DS (armsWhole M O L).C))
    (hneed : sig.need ≤ calleeNeed) (hpins : HPins M (L2 := L2)) (hg : GhostOK M O L sig mN rg mA)
    (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (b0 : β)
    (t : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (armsForm M O L rg mA).args (AY M O L S B d σ g lo b0) t.noMem)
    (hacc : (armsForm M O L rg mA).acc (AY M O L S B d σ g lo b0) t.noMem)
    (hm : m ⊨ (armsForm M O L rg mA).pre (AY M O L S B d σ g lo b0) t.noMem ∗ R) :
    ∃ (x : PinsB.CArgs α) (F : SepProp),
      ((armsForm M O L rg mA).pre (AY M O L S B d σ g lo b0) t.noMem ⊢ (PinsB.pC sig mN).pre x t.noMem ∗ F) ∧
      (PinsB.pC sig mN).args x t.noMem ∧ (PinsB.pC sig mN).acc x t.noMem ∧
      (∀ s, (PinsB.pC sig mN).res x t.noMem s →
        (PinsB.pC sig mN).post x t.noMem s ∗ F ⊢ (armsForm M O L rg mA).post (AY M O L S B d σ g lo b0) t.noMem s) ∧
      (∀ s, (PinsB.pC sig mN).res x t.noMem s → (armsForm M O L rg mA).res (AY M O L S B d σ g lo b0) t.noMem s) ∧
      (∀ a s, (PinsB.pC sig mN).ends x t.noMem a s →
        (armsForm M O L rg mA).ends (AY M O L S B d σ g lo b0) t.noMem a s) := by
  obtain ⟨h14, h15, hrg, hlo, hneed'⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B := hA
  have hDA' : DeclAcc S d := hDA
  have e : (armsForm M O L rg mA).pre (AY M O L S B d σ g lo b0) t.noMem ∗ R =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗ (PC O S B g g.phi ∗ frameW M O S B d σ g)) ∗
        (memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ∗ R) := by
    show (ACellsR (armsWhole M O L) S B d σ g ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ R = _
    rw [acells_split M O L]
    exact sepConj_assoc _ _ _
  rw [e] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := sat_pure_ofW hm
  have hphi : g.phi < 2 ^ 64 := ConLecheX86.F2.Prove.F9.IfaceWholeM.phi_lt_of_pureW O hP
  have hlen : 8192 + 4 * g.w.hs.length ≤ M.endB := hP.2.2.2.1
  have hpin : ConLecheX86.Prove.F9.Pin.PinsOK σ.rs.store g.w.hs := hpins σ g.w hP.1
  obtain ⟨himg, -, henv, hH, -⟩ := hP.1
  have henv' : ConLecheX86.F2.Prove.F7.EnvOKW (fvW σ) σ.rs.store g.w.img g.w.env := henv
  obtain ⟨env, hdenv⟩ := Option.isSome_iff_exists.mp henv'.envDec
  have hwk : WkOK σ.rs.store (fvW σ).wk := by
    first
      | exact hH.wkOK
      | (intro k; rw [← (hH k).2]; exact ConLecheX86.F2.Prove.F9.PinsB.pins_wk hpin k)
  have hokv : EnvOKV σ.rs.store (fvW σ) env := envOKV_ofT himg.wf henv'.rep hdenv hwk
  obtain ⟨a, Rx, hsr, hdc, hxa, hmA⟩ := hg (AY M O L S B d σ g lo b0) t.noMem env hrg hP
  have hdc' : DeclCells S d = (sig.xcells a ∗ Rx) := hdc
  refine ⟨⟨ghostP O S B σ g lo env, a⟩, Rx ∗ frameV M O S B σ g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show ACellsR (armsWhole M O L) S B d σ g ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) ⊢
      (PC O S B g g.phi ∗ sig.xcells a ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗
        (Rx ∗ frameV M O S B σ g)
    rw [acells_split M O L]
    refine entails_trans (bp_ent_of_eq (sepConj_assoc _ _ _)) (pure_elim fun _ => bp_ent_of_eq ?_)
    show (PC O S B g g.phi ∗ (DeclCells S d ∗ frameV M O S B σ g)) ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat) = _
    rw [hdc']
    ac_rfl
  ·
    refine ⟨h14, h15, hsr, ⟨himg, henv'.rep, hokv, hpin, hphi, hlo⟩, ?_⟩
    have hn : lo.toNat + calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed'
    show lo.toNat + sig.need ≤ t.noMem.regs.rsp.toBitVec.toNat
    omega
  ·
    obtain ⟨hsa, -, hea, -⟩ := hP.2.1 hA'
    exact ⟨⟨hsa, hea, (RdOK.of_wr hA'.1).sub 8192 _ hlen⟩, hxa hDA', hSA⟩
  ·
    intro s hres
    obtain ⟨b, hb, hrax⟩ := hres
    have hrax' : s.regs.rax.toBitVec = if b then 1#64 else 0#64 := hrax
    have hb' : mN (ghostP O S B σ g lo env) a = some b := hb
    have hmA' : mA (AY M O L S B d σ g lo b0) = .ok (b, σ) := by
      have h1 : mA (AY M O L S B d σ g lo b0) = pureChk (mN (ghostP O S B σ g lo env) a) σ := hmA
      rw [h1, hb']
      try rfl
    show (∃∗ f' : Nat, ⌜f' ≤ g.phi⌝ ∗ (PC O S B g f' ∗ sig.xcells a ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))) ∗ (Rx ∗ frameV M O S B σ g) ⊢
      ∃∗ v : Bool, ∃∗ p : DS (armsWhole M O L).C × (armsWhole M O L).G,
        ⌜mA (AY M O L S B d σ g lo b0) = .ok (v, p.1) ∧ resZ v p.1 s ∧ (armsWhole M O L).Grows σ g p.1 p.2⌝ ∗
          (ACellsR (armsWhole M O L) S B d p.1 p.2 ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))
    refine entails_trans (bp_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun f' => ?_)
    refine entails_trans (bp_ent_of_eq (sepConj_assoc _ _ _)) (pure_elim fun hf' => ?_)
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_
      (sepExists_intro ((σ, ({ g with phi := f' } : DG O)) : DS (armsWhole M O L).C × (armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ⟨hmA', ?_, ?_⟩)
    · show (PC O S B g f' ∗ sig.xcells a ∗ memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗
          (Rx ∗ frameV M O S B σ g) ⊢
        ACellsR (armsWhole M O L) S B d σ ({ g with phi := f' } : DG O) ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)
      rw [acells_split M O L]
      refine entails_trans ?_ (bp_ent_of_eq (sepConj_assoc _ _ _).symm)
      refine entails_trans ?_ (pure_intro ⟨hP.1, hP.2.1, Nat.le_trans hf' hP.2.2.1, hP.2.2.2⟩)
      apply bp_ent_of_eq
      show _ = (PC O S B g f' ∗ (DeclCells S d ∗ frameV M O S B σ g)) ∗
        memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat)
      rw [hdc']
      ac_rfl
    · show (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true
      rw [hrax']
      cases b <;> decide
    · show GrowsW O σ g σ ({ g with phi := f' } : DG O)
      exact ConLecheX86.F2.Prove.F9.Arms.Whole.growsW_refl O O.grows_refl σ g
  · intro _ _
    trivial
  · intro _ _ he
    exact he

theorem pc_bridge {α β : Type} (sig : PinsB.PSig α) (mN : PinsB.PArgs → α → Option Bool)
    (rg : AArgsR (armsWhole M O L) β → MachineData → Prop)
    (mA : AArgsR (armsWhole M O L) β → Except Exit (Bool × DS (armsWhole M O L).C))
    (hneed : sig.need ≤ calleeNeed) (hpins : HPins M (L2 := L2)) (hg : GhostOK M O L sig mN rg mA)
    (h : (PinsB.pC sig mN).Meets 0 l) : (armsForm M O L rg mA).Meets 0 l :=
  meets_refine_res h fun y t m R hargs hacc hm =>
    pc_pre M O L sig mN rg mA hneed hpins hg y.S y.B y.d y.σ y.g y.lo y.a t m R hargs hacc hm

/-- **A record value's check facts** from the arms' form over the map. -/
theorem cvA_ok {σ : St L2} {d : DeclImg} {cv : CValH} {k : Nat}
    (hwf : σ.rs.store.WF) (hcv : CVLiveR (armsWhole M O L) σ cv)
    (hat : LpsAt d.bw d.top k cv.lps) (htop : d.top ≤ d.bw.length)
    (hdn : (σ.rs.store.decNs cv.lps).isSome) (hnw : d.bb.toNat + 8 * d.bw.length < 2 ^ 64)
    (hbl : d.bw.length ≤ 2 ^ 32) :
    PinsB.CvA.ok σ.rs.store ⟨⟨d.bb, d.bw, k⟩, cv⟩ := by
  obtain ⟨⟨⟨_, hn32⟩, v, hv⟩, ⟨_, ht32⟩, hte⟩ := hcv
  have hdN : (σ.rs.store.decodeN cv.name).isSome := hwf.decodes_node hv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hdN
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hdn
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hte
  refine ⟨⟨⟨Nat.le_trans hat.1 htop, hat.2.1, hat.2.2⟩, hnw, (show d.bw.length < 2 ^ 58 by omega)⟩, hn32, ht32,
    ⟨n, ps, ty⟩, ConLecheX86.Link.decCV_iff.mpr ⟨hn, hps, hty⟩⟩

/-- **`quot_preds_ok`** over the map, under the pin view `hpins`. -/
theorem quotPreds_bridge_of (hpins : HPins M (L2 := L2))
    (h : ConLecheX86.F2.Prove.F9.PinsB.QuotPreds.quotPredsC.Meets 0 l) :
    (quotPredsCR (armsWhole M O L)).Meets 0 l :=
  pc_bridge M O L ConLecheX86.F2.Prove.F9.PinsB.QuotPreds.sig (fun x k => some (quotPredsOkH x.st x.V k))
    (fun x t => t.regs.rdi.toBitVec.toNat = quotCode x.a)
    (fun x => pureChk ((armsWhole M O L).K.quotPredsOkH (stOR (armsWhole M O L) x.σ) (fvxR (armsWhole M O L) x).wk
      (fvxR (armsWhole M O L) x) x.a) x.σ)
    (by decide) hpins
    (fun y _ _ hr _ => ⟨y.a, DeclCells y.S y.d, hr, (emp_sepConj _).symm, fun _ => trivial, rfl⟩) h

/-- The value checks' facts from `regsNLT` (`lit_shape_ok`'s ghost), over the map. -/
theorem ghost_nlt {mN : PinsB.PArgs → PinsB.CvA → Option Bool}
    {mA : AArgsR (armsWhole M O L) CvL → Except Exit (Bool × DS (armsWhole M O L).C)} {need : Nat}
    (hdn : ∀ y t, regsNLTR (armsWhole M O L) y t → ((stOR (armsWhole M O L) y.σ).decNs y.a.cv.lps).isSome)
    (hnw : ∀ y t, regsNLTR (armsWhole M O L) y t → y.d.bb.toNat + 8 * y.d.bw.length < 2 ^ 64)
    (hbl : ∀ y t, regsNLTR (armsWhole M O L) y t → y.d.bw.length ≤ 2 ^ 32)
    (hm : ∀ (y : AArgsR (armsWhole M O L) CvL) env (k : Nat),
      mA y = pureChk (mN (ghostP O y.S y.B y.σ y.g y.lo env) ⟨⟨y.d.bb, y.d.bw, k⟩, y.a.cv⟩) y.σ) :
    GhostOK M O L (PinsB.cvSig need) mN (regsNLTR (armsWhole M O L)) mA := by
  intro y t env hr hP
  have hr' := hr
  obtain ⟨hdi, hsi, hdx, hLp, hcv0⟩ := hr'
  have hcv : CVLiveR (armsWhole M O L) y.σ y.a.cv := by
    first
      | exact hcv0
      | exact hcv0.1
  obtain ⟨⟨k, hL, hat⟩, hrest⟩ := hLp
  have htop : y.d.top ≤ y.d.bw.length := by
    first
      | exact hrest
      | exact hrest.2.1
  have hwf : (St.rs y.σ).store.WF := hP.1.1.wf
  refine ⟨⟨⟨y.d.bb, y.d.bw, k⟩, y.a.cv⟩, _, ⟨hdi, hsi.trans hL, hdx,
    cvA_ok M O L hwf hcv hat htop (hdn y t hr) (hnw y t hr) (hbl y t hr)⟩,
    declCells_block y.S y.d k, lacc_of y.S y.d k, hm y env k⟩

/-- The quotient checks' facts from `regsQNLT` (`quot_pin_hit`'s and `quot_form_ok`'s ghost), over the map. -/
theorem ghost_qnlt {mN : PinsB.PArgs → PinsB.QuotPin.QK → Option Bool}
    {mA : AArgsR (armsWhole M O L) (QuotKind × CvL) → Except Exit (Bool × DS (armsWhole M O L).C)} {need : Nat}
    (hdn : ∀ y t, regsQNLTR (armsWhole M O L) y t → ((stOR (armsWhole M O L) y.σ).decNs y.a.2.cv.lps).isSome)
    (hnw : ∀ y t, regsQNLTR (armsWhole M O L) y t → y.d.bb.toNat + 8 * y.d.bw.length < 2 ^ 64)
    (hbl : ∀ y t, regsQNLTR (armsWhole M O L) y t → y.d.bw.length ≤ 2 ^ 32)
    (hm : ∀ (y : AArgsR (armsWhole M O L) (QuotKind × CvL)) env (k : Nat),
      mA y = pureChk (mN (ghostP O y.S y.B y.σ y.g y.lo env) ⟨⟨y.d.bb, y.d.bw, k⟩, y.a.2.cv, y.a.1⟩) y.σ) :
    GhostOK M O L (PinsB.QuotPin.qkSig need) mN (regsQNLTR (armsWhole M O L)) mA := by
  intro y t env hr hP
  have hr' := hr
  obtain ⟨hdi, hsi, hdx, hcx, hLp, hcv0⟩ := hr'
  have hcv : CVLiveR (armsWhole M O L) y.σ y.a.2.cv := by
    first
      | exact hcv0
      | exact hcv0.1
  obtain ⟨⟨k, hL, hat⟩, hrest⟩ := hLp
  have htop : y.d.top ≤ y.d.bw.length := by
    first
      | exact hrest
      | exact hrest.2.1
  have hwf : (St.rs y.σ).store.WF := hP.1.1.wf
  refine ⟨⟨⟨y.d.bb, y.d.bw, k⟩, y.a.2.cv, y.a.1⟩, _, ⟨hdi.trans (quotCode_slot _), hsi, hdx.trans hL, hcx,
    cvA_ok M O L hwf hcv hat htop (hdn y t hr) (hnw y t hr) (hbl y t hr)⟩,
    declCells_block y.S y.d k, lacc_of y.S y.d k, hm y env k⟩

/-- **`lit_shape_ok`** over the map, under the pin view and the three facts of the arms' form. -/
theorem litShape_bridge_of (hpins : HPins M (L2 := L2))
    (hdn : ∀ y t, regsNLTR (armsWhole M O L) y t → ((stOR (armsWhole M O L) y.σ).decNs y.a.cv.lps).isSome)
    (hnw : ∀ y t, regsNLTR (armsWhole M O L) y t → y.d.bb.toNat + 8 * y.d.bw.length < 2 ^ 64)
    (hbl : ∀ y t, regsNLTR (armsWhole M O L) y t → y.d.bw.length ≤ 2 ^ 32)
    (h : ConLecheX86.F2.Prove.F9.PinsB.LitShape.litShapeC.Meets 0 l) :
    (litShapeCR (armsWhole M O L)).Meets 0 l :=
  pc_bridge M O L (PinsB.cvSig 32) (fun x a => litShapeOkH x.st a.cv) (regsNLTR (armsWhole M O L))
    (fun x => pureChk ((armsWhole M O L).K.litShapeOkH (stOR (armsWhole M O L) x.σ) (fvxR (armsWhole M O L) x).wk
      x.a.cv) x.σ)
    (by show (32 : Nat) ≤ 2048; omega) hpins (ghost_nlt M O L hdn hnw hbl (fun _ _ _ => rfl)) h

/-- **`quot_pin_hit`** over the map, under the pin view and the three facts of the arms' form. -/
theorem quotPin_bridge_of (hpins : HPins M (L2 := L2))
    (hdn : ∀ y t, regsQNLTR (armsWhole M O L) y t → ((stOR (armsWhole M O L) y.σ).decNs y.a.2.cv.lps).isSome)
    (hnw : ∀ y t, regsQNLTR (armsWhole M O L) y t → y.d.bb.toNat + 8 * y.d.bw.length < 2 ^ 64)
    (hbl : ∀ y t, regsQNLTR (armsWhole M O L) y t → y.d.bw.length ≤ 2 ^ 32)
    (h : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 l) :
    (quotPinCR (armsWhole M O L)).Meets 0 l :=
  pc_bridge M O L (PinsB.QuotPin.qkSig 112) (fun x a => quotPinHitH x.st a.k a.cv) (regsQNLTR (armsWhole M O L))
    (fun x => pureChk ((armsWhole M O L).K.quotPinHitH (stOR (armsWhole M O L) x.σ) x.a.1 x.a.2.cv) x.σ)
    (by show (112 : Nat) ≤ 2048; omega) hpins (ghost_qnlt M O L hdn hnw hbl (fun _ _ _ => rfl)) h

/-- **`quot_form_ok`** over the map, under the pin view and the three facts of the arms' form. -/
theorem quotForm_bridge_of (hpins : HPins M (L2 := L2))
    (hdn : ∀ y t, regsQNLTR (armsWhole M O L) y t → ((stOR (armsWhole M O L) y.σ).decNs y.a.2.cv.lps).isSome)
    (hnw : ∀ y t, regsQNLTR (armsWhole M O L) y t → y.d.bb.toNat + 8 * y.d.bw.length < 2 ^ 64)
    (hbl : ∀ y t, regsQNLTR (armsWhole M O L) y t → y.d.bw.length ≤ 2 ^ 32)
    (h : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 l) :
    (quotFormCR (armsWhole M O L)).Meets 0 l :=
  pc_bridge M O L (PinsB.QuotPin.qkSig 128) (fun x a => quotFormOkH x.st x.V a.k a.cv)
    (regsQNLTR (armsWhole M O L))
    (fun x => pureChk ((armsWhole M O L).K.quotFormOkH (stOR (armsWhole M O L) x.σ) (fvxR (armsWhole M O L) x).wk
      (fvxR (armsWhole M O L) x) x.a.1 x.a.2.cv) x.σ)
    (by show (128 : Nat) ≤ 2048; omega) hpins (ghost_qnlt M O L hdn hnw hbl (fun _ _ _ => rfl)) h

/-- The pin view of the whole view over the map: `HOKW.bi` (the fourth conjunct of `WholeM.WholeRep M`). -/
theorem hpinsW : HPins M (L2 := L2) := fun _ _ hr => hr.2.2.2.1.bi

theorem litShape_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.LitShape.litShapeC.Meets 0 l) :
    (litShapeCR (armsWhole M O L)).Meets 0 l :=
  litShape_bridge_of M O L (hpinsW M) (fun _ _ hr => hr.2.2.2.2.2) (fun _ _ hr => hr.2.2.2.1.2.2.2)
    (fun _ _ hr => hr.2.2.2.1.2.1) h

theorem quotPin_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 l) :
    (quotPinCR (armsWhole M O L)).Meets 0 l :=
  quotPin_bridge_of M O L (hpinsW M) (fun _ _ hr => hr.2.2.2.2.2.2) (fun _ _ hr => hr.2.2.2.2.1.2.2.2)
    (fun _ _ hr => hr.2.2.2.2.1.2.1) h

/-- **`quot_preds_ok`** over the map: `PinsB.QuotPreds.quotPredsC` gives `quotPredsC (armsWhole M O L)`. -/
theorem quotPreds_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.QuotPreds.quotPredsC.Meets 0 l) :
    (quotPredsCR (armsWhole M O L)).Meets 0 l :=
  quotPreds_bridge_of M O L (hpinsW M) h

theorem quotForm_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 l) :
    (quotFormCR (armsWhole M O L)).Meets 0 l :=
  quotForm_bridge_of M O L (hpinsW M) (fun _ _ hr => hr.2.2.2.2.2.2) (fun _ _ hr => hr.2.2.2.2.1.2.2.2)
    (fun _ _ hr => hr.2.2.2.2.1.2.1) h

end View

end ConLecheX86.F2.Prove.F9.Arms.BridgePinsM
