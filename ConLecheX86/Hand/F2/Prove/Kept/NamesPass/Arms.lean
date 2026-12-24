import ConLecheX86.Hand.F2.Prove.Kept.NamesPass.WholeC
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.ArmsM
import ConLecheX86.Hand.F2.Prove.F9.NamesPassC
import ConLecheX86.Hand.F2.Prove.F9.CurLawsAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice slice_split declRest declCells_split)
open ConLecheX86.F2.Prove.F9.Arms (AArgsR ACellsR PassA ValRec resPass namesPassCR)
open ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM (restXM restW_splitM pureW_partsM)
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesPass

variable [XHost] {L2 : Lim2} (M : LMap) (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- What a live record of the three kinds says of its two roots. -/
theorem valRec_facts {O : Outer L2} {σ : St L2} {g : DG O} {r : DeclH} {cv : CValH} {v : Handle} (h : LiveGW O σ g r) (hv : ValRec r cv v) :
    LiveE σ cv.type ∧ LiveE σ v ∧ σ.rs.store.Stretch g.w.img.us 2 (max cv.type v) := by
  obtain ⟨-, hh, -, hs⟩ := h
  rcases hv with ⟨h', rfl⟩ | rfl | rfl <;> exact ⟨hh.1.2, hh.2, hs⟩

set_option maxHeartbeats 1000000 in
/-- **The refinement at one entry**, at every map. -/
theorem pass_arms_pre (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O) (y : AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) PassA) (t : MachineData) (m : Mem 64)
    (R : SepProp) (hargs : (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).args y t.noMem) (hacc : (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).acc y t.noMem) (hm : m ⊨ (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ∗ R) :
    ∃ (x : PWArgs) (F : SepProp), ((namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ⊢ (passWholeC M L2).pre x t.noMem ∗ F) ∧ (passWholeC M L2).args x t.noMem ∧ (passWholeC M L2).acc x t.noMem ∧
      (∀ s, (passWholeC M L2).res x t.noMem s → ((passWholeC M L2).post x t.noMem s ∗ F ⊢ (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).post y t.noMem s)) ∧
      (∀ s, (passWholeC M L2).res x t.noMem s → (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).res y t.noMem s) ∧
      (∀ a s, (passWholeC M L2).ends x t.noMem a s → (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).ends y t.noMem a s) := by
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, ⟨⟨j, hL, hat⟩, hbl, htop, hnw⟩, hval, hRL, hcurOK, h8, hbit⟩, hlo, hneed⟩ := hargs
  obtain ⟨hlt, hlv, hway⟩ := valRec_facts hRL hval
  have hcur : CurW O y.σ y.g := hcurOK
  have hjK : j + lpsWords y.a.cv.lps.length ≤ y.d.bw.length := Nat.le_trans hat.1 htop
  have hj : j ≤ y.d.bw.length := by omega
  have hsl : ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)).length = lpsWords y.a.cv.lps.length := by rw [List.length_take, List.length_drop]; omega
  have hn : y.a.cv.lps.length + 1 ≤ 2 * ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)).length := by rw [hsl]; unfold lpsWords; omega
  have hpl := pvOf_length hn
  have hsplit := fun σ g => acells_split M O y.S y.B y.d σ g j (lpsWords y.a.cv.lps.length) y.a.cv.lps.length hj hn
  have e : (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem = (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g⌝ ∗
      (((y.d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂* pvOf ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)) y.a.cv.lps.length) ∗ (ConLecheX86.F2.Prove.View.WholeM.WholeCells M y.S y.B y.g.w ∗
        (((y.S + 56#64) ↦₆₄ y.g.lim) ∗ arest O y.S y.B y.d y.σ y.g j (lpsWords y.a.cv.lps.length) y.a.cv.lps.length)))) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) := by
    exact congrArg (· ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (hsplit y.σ y.g)
  rw [e, sepConj_assoc (⌜_⌝ ∗ _)] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  obtain ⟨hrep, hAW, hphi, hH8⟩ := pureW_partsM O M hP
  refine ⟨⟨⟨y.S, y.B, fvW y.σ, y.g.w, (St.rs y.σ), y.g.lim, y.lo, pvOf ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)) y.a.cv.lps.length, y.a.v⟩, y.σ.cur, y.a.cv.type, y.a.v⟩,
    ((y.d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂* pvOf ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)) y.a.cv.lps.length) ∗ arest O y.S y.B y.d y.σ y.g j (lpsWords y.a.cv.lps.length) y.a.cv.lps.length,
    ?_, ⟨h14, h15, ⟨hdx, hcx, by rw [h8]; cases y.a.b <;> decide⟩, hrep, hlt.2, hlv.2, Nat.le_trans (Nat.add_le_add_left (by decide) _) hlo, Nat.le_trans (Nat.add_le_add_left (by decide) _) hneed⟩, ⟨hAW hacc.1.1, hacc.2⟩, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    rw [e, sepConj_assoc]
    refine pure_elim fun _ => ?_
    show _ ⊢ PWCells M _ y.g.w _ ∗ _
    unfold PWCells
    have key : ∀ (W Lc Mc Lv X : SepProp), (Lv ∗ (W ∗ (Lc ∗ X))) ∗ Mc = (W ∗ (Lc ∗ Mc)) ∗ (Lv ∗ X) := fun W Lc Mc Lv X => by ac_rfl
    exact Entails.of_eq (key _ _ _ _ _)
  ·
    intro s _
    show (∃∗ b : Bool, ∃∗ p : FrLpu.Img × FrLater.Img, _) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun b => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun p => ?_
    obtain ⟨f', l'⟩ := p
    rw [sepConj_assoc]
    refine pure_elim fun hφ => ?_
    obtain ⟨⟨hrep', hsame, hlater⟩, h1, hax⟩ := hφ
    obtain ⟨σ', hσ'⟩ : ∃ σ' : St L2, σ' = markM (CW L2) y.a.cv y.a.v y.σ := ⟨_, rfl⟩
    have hrs : St.rs σ' = St.rs y.σ := by rw [hσ']; rfl
    have henvs : σ'.env = y.σ.env ∧ σ'.wk = y.σ.wk ∧ σ'.pins = y.σ.pins ∧ σ'.inl = y.σ.inl ∧ σ'.pst = y.σ.pst := by rw [hσ']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hc' : σ'.cur = max y.σ.cur (max y.a.cv.type y.a.v) := by rw [hσ']; rfl
    have hsame : FrLpu.Same y.g.w.kept.mem.fr.lpu f' := hsame
    have hlater : FrLater.Same y.g.w.kept.mem.fr.later l' := hlater
    obtain ⟨o', hog, hoc⟩ := hO y.S y.B y.σ σ' y.g.o ⟨by rw [hrs]; exact Store.Ext.refl _, henvs.2.2.2.2, henvs.2.2.1, henvs.2.2.2.1⟩
    let g' : DG O := { y.g with w := nlImg y.g.w f' l', o := o' }
    have hgrows : GrowsW O y.σ y.g σ' g' := by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, -, c16, c17, c18⟩ :=
        ConLecheX86.Hand.Compose.LaterLend.growsW_UL O y.σ y.g y.g.w.kept.gen y.g.w.kept.walk f' l' rfl hsame hlater
      exact ⟨by rw [hrs]; exact c1, by rw [henvs.1]; exact c2, henvs.2.1, henvs.2.2.1, c5, c6, c7, c8, c9, c10, c11, c12, c13, newAtW_refl O y.g, hog, c16, fireNewW_of_off_eq O rfl, by rw [hrs]; exact c18⟩
    have hfv : fvW σ' = fvW y.σ := by unfold fvW; rw [henvs.1, henvs.2.1]
    have hPure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B σ' g' := by
      refine ⟨by rw [hfv, hrs]; exact hrep', ?_, hphi, hH8, tabsZeroOK_growsW O hgrows hP.2.2.2.2.1, hgrows.1.ctx.trans hP.2.2.2.2.2⟩
      intro hacc
      obtain ⟨hsa, hta, hea, hka⟩ := hAW hacc
      exact ⟨hsa, hta, hea, ConLecheX86.Hand.Compose.LaterKept.keptAccW_L (ConLecheX86.Hand.Compose.LpuKept.keptAccW_U hka rfl hsame) hlater⟩
    have hcur' : CurW O σ' g' := ConLecheX86.F2.Prove.F9.Cur.curW_max hcur hgrows (max_root hlt hlv).1 (Nat.max_lt.mpr ⟨hlt.1.2, hlv.1.2⟩) hway hc'
    have hres : resPass (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.a σ' s := by
      rw [hσ']
      cases b with
      | false => exact .inr (BitVec.eq_of_toNat_eq hax)
      | true =>
        have hb : y.a.b = true := by
          have h2 := h1 rfl
          rw [show t.noMem.regs.r8.toBitVec = _ from h8] at h2
          cases hb : y.a.b with
          | true => rfl
          | false => rw [hb] at h2; exact absurd h2 (by decide)
        exact .inl ⟨BitVec.eq_of_toNat_eq hax, hbit hb⟩
    refine entails_trans ?_ (sepExists_intro ((σ', g') : DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C × (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ⟨hσ', hres, hgrows, hcur'⟩)
    show _ ⊢ (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B σ' g') ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    refine entails_trans ?_ (Entails.of_eq (congrArg (· ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (hsplit σ' g')).symm)
    show _ ⊢ (_ ∗ _) ∗ _
    rw [sepConj_assoc]
    refine entails_trans ?_ (pure_intro hPure)
    show PWCells M _ (nlImg y.g.w f' l') _ ∗ _ ⊢ _
    unfold PWCells arest restXM
    have key : ∀ (W Lc Mc Lv D1 T1 Fu Tw Oc Oc' : SepProp), (Oc ⊢ Oc') → (W ∗ (Lc ∗ Mc)) ∗ (Lv ∗ (D1 ∗ (T1 ∗ (Fu ∗ (Tw ∗ Oc))))) ⊢ (Lv ∗ (W ∗ (Lc ∗ (D1 ∗ (T1 ∗ (Fu ∗ (Tw ∗ Oc'))))))) ∗ Mc := by
      intro W Lc Mc Lv D1 T1 Fu Tw Oc Oc' hc
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hc)))))) ?_
      exact Entails.of_eq (by ac_rfl)
    exact key _ _ _ _ _ _ _ _ _ _ hoc

/-- **`names_pass` in the arms' form.** -/
theorem pass_arms (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O) {l : Int64} (h : (passWholeC M L2).Meets 0 l) : (namesPassCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h fun y t m R hargs hacc hm => pass_arms_pre M O L hO y t m R hargs hacc hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesPass
