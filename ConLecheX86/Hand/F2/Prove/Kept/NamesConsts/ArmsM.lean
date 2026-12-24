import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Whole
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice slice_split declRest declCells_split resZ_of_toNat)
open ConLecheX86.F2.Prove.F9.Arms (AArgsR LpsE NcSays namesConstsCR ACellsR)
open ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM (restXM restW_splitM pureW_partsM)
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost] {L2 : Lim2} (M : LMap) (O : Outer L2)

/-- The rest of the arms' cells: the declaration's block but the list, the fuel, the tower and the outer areas. -/
def arest (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (j K n : Nat) : SepProp :=
  declRest S d j K ∗ (((d.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (4 * (n + 1))) ↦₃₂* tailOf ((d.bw.drop j).take K) n) ∗ (ConLecheX86.Prove.Env.FuelCell S g.phi ∗ restXM O S B σ g))

theorem acells_split (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (j K n : Nat) (hj : j ≤ d.bw.length) (hn : n + 1 ≤ 2 * ((d.bw.drop j).take K).length) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) = ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
      (((d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂* pvOf ((d.bw.drop j).take K) n) ∗ (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗ (((S + 56#64) ↦₆₄ g.lim) ∗ arest O S B d σ g j K n))) := by
  rw [declCells_split S d j K hj, slice_split _ _ n hn, ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole, restW_splitM]
  unfold arest
  ac_rfl

/-- The layout after a call. -/
def ncG (g : DG O) (img' : StoreImg2) (f' : FrLpu.Img) (o : O.O) : DG O := { g with w := ncImg g.w img' f', o := o }

variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

set_option maxHeartbeats 1000000 in
/-- **The refinement at one entry**, at every map. -/
theorem names_arms_pre (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O) (y : AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) LpsE) (t : MachineData) (m : Mem 64)
    (R : SepProp) (hargs : (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).args y t.noMem)
    (hacc : (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).acc y t.noMem)
    (hm : m ⊨ (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ∗ R) :
    ∃ (x : WArgsN) (F : SepProp), ((namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ⊢ (namesWholeC false M L2).pre x t.noMem ∗ F) ∧
      (namesWholeC false M L2).args x t.noMem ∧ (namesWholeC false M L2).acc x t.noMem ∧
      (∀ s, (namesWholeC false M L2).res x t.noMem s → ((namesWholeC false M L2).post x t.noMem s ∗ F ⊢ (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).post y t.noMem s)) ∧
      (∀ s, (namesWholeC false M L2).res x t.noMem s → (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).res y t.noMem s) ∧
      (∀ a s, (namesWholeC false M L2).ends x t.noMem a s → (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).ends y t.noMem a s) := by
  obtain ⟨h14, h15, ⟨hdi, hsi, ⟨⟨j, hL, hat⟩, hbl, htop, hnw⟩, ⟨hlive, hdec⟩⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap y.S y.B := hA
  have hDA' : DeclRd y.S y.d := hDA
  have hlo' : y.lo.toNat + 331776 ≤ y.g.lim.toNat := hlo
  have hneed' : y.lo.toNat + 2048 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hjK : j + lpsWords y.a.lps.length ≤ y.d.bw.length := Nat.le_trans hat.1 htop
  have hj : j ≤ y.d.bw.length := by omega
  have hsl : ((y.d.bw.drop j).take (lpsWords y.a.lps.length)).length = lpsWords y.a.lps.length := by rw [List.length_take, List.length_drop]; omega
  have hn : y.a.lps.length + 1 ≤ 2 * ((y.d.bw.drop j).take (lpsWords y.a.lps.length)).length := by rw [hsl]; unfold lpsWords; omega
  have hpl := pvOf_length hn
  have hsplit := fun σ g => acells_split M O y.S y.B y.d σ g j (lpsWords y.a.lps.length) y.a.lps.length hj hn
  have e : (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem = (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g⌝ ∗
      (((y.d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂* pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) ∗ (ConLecheX86.F2.Prove.View.WholeM.WholeCells M y.S y.B y.g.w ∗
        (((y.S + 56#64) ↦₆₄ y.g.lim) ∗ arest O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length)))) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) := by
    exact congrArg (· ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (hsplit y.σ y.g)
  rw [e, sepConj_assoc (⌜_⌝ ∗ _)] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  obtain ⟨hrep, hAW, hphi, hH8⟩ := pureW_partsM O M hP
  have hwa := hAW hA'
  have hnames : ConLecheX86.Prove.F9.Lp.names (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) = y.a.lps := by
    refine names_pv hn fun i hi => ?_
    rw [u32At_slice y.d.bw j (lpsWords y.a.lps.length) (i + 1) (by unfold lpsWords; omega)]
    exact hat.2.2 i hi
  have hps : ConLecheX86.Prove.F9.Lp.PsOK (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) := by
    refine psOK_pv hn ?_
    rw [u32At_slice y.d.bw j (lpsWords y.a.lps.length) 0 (by unfold lpsWords; omega)]
    exact hat.2.1
  refine ⟨⟨y.S, y.B, fvW y.σ, y.g.w, (St.rs y.σ), y.g.lim, y.lo, pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length, y.a.e⟩,
    arest O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    rw [e, sepConj_assoc]
    refine pure_elim fun _ => ?_
    show _ ⊢ WCells false M _ y.g.w t.noMem.regs.rdi.toBitVec _ ∗ _
    rw [hdi, hL]
    unfold WCells lst
    simp only [Bool.false_eq_true, ite_false]
    exact Entails.of_eq (by ac_rfl)
  · exact ⟨h14, h15, hsi, hrep, hdec, hps, by show y.lo.toNat + 80 ≤ y.g.lim.toNat; omega, by show y.lo.toNat + 80 ≤ _; omega⟩
  · refine ⟨hwa, hSA, ?_⟩
    show RdOK t.noMem.regs.rdi.toBitVec (4 * (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length).length)
    rw [hdi, hL, hpl]
    exact (hDA'.2.2).sub (8 * j) _ (by unfold lpsWords at hjK; omega)
  ·
    intro s _
    show (∃∗ b : Bool, ∃∗ p : Store × StoreImg2 × FrLpu.Img, _) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun b => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun p => ?_
    obtain ⟨st', img', f'⟩ := p
    rw [sepConj_assoc]
    refine pure_elim fun hφ => ?_
    obtain ⟨⟨hrep', hsame, hfw, hst, hsay⟩, hax⟩ := hφ
    have hrep' : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW y.σ) (ncImg y.g.w img' f') { (St.rs y.σ) with store := st' } := hrep'
    have hsame : FrLpu.Same y.g.w.kept.mem.fr.lpu f' := hsame
    have hfw : ConLecheX86.F2.Prove.Kept.Fresh.FreshWords (St.rs y.σ).store y.g.w.img img' := hfw
    have hst : st' = { (St.rs y.σ).store with res := st'.res } := hst
    have hsay : NcStore (fvW y.σ) (St.rs y.σ).store (ConLecheX86.Prove.F9.Lp.names (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)) y.a.e b st' := hsay
    rw [hnames] at hsay
    have hext : (St.rs y.σ).store.Ext st' := by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
    let σ' : St L2 := { y.σ with core := (CW L2).withStore y.σ.core st' }
    obtain ⟨o', hog, hoc⟩ := hO y.S y.B y.σ σ' y.g.o ⟨hext, rfl, rfl, rfl⟩
    let g' := ncG O y.g img' f' o'
    have hhot : HotGeomW y.g.w.img img' := by rw [hfw.1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    have hgrows : GrowsW O y.σ y.g σ' g' := by
      obtain ⟨-, c2, c3, c4, c5, c6, c7, c8, c9, c10, -, c12, c13, -, -, -, -, -⟩ := ConLecheX86.Hand.Compose.LpuLend.growsW_U O y.σ y.g y.g.w.kept.gen y.g.w.kept.walk f' rfl hsame
      exact ⟨hext, c2, c3, c4, c5, c6, c7, c8, c9, c10, hfw.2.1, c12, c13, newAtW_refl O y.g, hog, hhot, fireNewW_of_off_eq O rfl, ConLecheX86.F2.Compose.Bridge.KeptMark.kpads_of_freshW hst hfw.2⟩
    have hPure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B σ' g' := by
      refine ⟨hrep', ?_, hphi, hH8, tabsZeroOK_growsW O hgrows hP.2.2.2.2.1, hgrows.1.ctx.trans hP.2.2.2.2.2⟩
      intro hacc
      obtain ⟨hsa, hta, hea, hka⟩ := hAW hacc
      exact ⟨ConLecheX86.Prove.Store.StoreAcc2.of_geom hsa hfw.2.1 hhot.1 hhot.2, hta, hea, ConLecheX86.Hand.Compose.LpuKept.keptAccW_U hka rfl hsame⟩
    have hsays : NcSays (CW L2) (ConLecheX86.F2.Prove.F9.Arms.Whole.KW L2) (fvW y.σ) y.a.lps y.a.e y.σ b σ' :=
      ncSays_of (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hdec hsay
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_ (sepExists_intro ((σ', g') : DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C × (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ⟨hsays, resZ_of_toNat hax, hgrows⟩)
    show _ ⊢ (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B σ' g') ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    refine entails_trans ?_ (Entails.of_eq (congrArg (· ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (hsplit σ' g')).symm)
    show _ ⊢ (_ ∗ _) ∗ _
    rw [sepConj_assoc]
    refine entails_trans ?_ (pure_intro hPure)
    show WCells false M _ (ncImg y.g.w img' f') t.noMem.regs.rdi.toBitVec _ ∗ _ ⊢ _
    rw [hdi, hL]
    unfold WCells lst arest restXM
    simp only [Bool.false_eq_true, ite_false]
    have key : ∀ (W Lc Mc Lv D1 T1 Fu Tw Oc Oc' : SepProp), (Oc ⊢ Oc') → (W ∗ (Lc ∗ (Mc ∗ Lv))) ∗ (D1 ∗ (T1 ∗ (Fu ∗ (Tw ∗ Oc)))) ⊢ (Lv ∗ (W ∗ (Lc ∗ (D1 ∗ (T1 ∗ (Fu ∗ (Tw ∗ Oc'))))))) ∗ Mc := by
      intro W Lc Mc Lv D1 T1 Fu Tw Oc Oc' hc
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hc))))) ?_
      exact Entails.of_eq (by ac_rfl)
    exact key _ _ _ _ _ _ _ _ _ _ hoc

/-- **`names_consts` in the arms' form.** -/
theorem names_arms (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O) {l : Int64} (h : (namesWholeC false M L2).Meets 0 l) :
    (namesConstsCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h fun y t m R hargs hacc hm => names_arms_pre M O L hO y t m R hargs hacc hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
