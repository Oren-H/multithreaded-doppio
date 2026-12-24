import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Whole
import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.F2.Compose.Bridge.LpsTier
import ConLecheX86.Compose.Bridge.CcvAllLP278
import ConLecheX86.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.F2.Prove.F11.CcvEight158

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice resZ_of_toNat)
open ConLecheX86.Compose.Bridge.CcvAllLP278 (sliceRO_split)
open ConLecheX86.F2.Prove.F9.Arms (CcvI NcSays LpsE)
open ConLecheX86.F2.Prove.F11 (TierI CcvFactsR CcvQ CcvW CcvCells CcvG CcvGT IGeom repAt_step)
open ConLecheX86.F2.Prove.F7 (KImg KRep KCells KAcc KGeom)
open ConLecheX86.F2.Prove.View (WholeImg WholeLaws)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView WholeCells WholeRep WholeAcc)
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost] {L2 : Lim2}

/-- The whole image of the knot's. -/
abbrev wimg {M : LMap} {L : WholeLaws L2} (x : KImg (wholeKView M L)) : WholeImg := ⟨x.img, x.tv, x.env, x.kept, x.hs⟩

/-- The knot's image after a call. -/
abbrev kimg {M : LMap} {L : WholeLaws L2} (x : KImg (wholeKView M L)) (img' : StoreImg2) (f' : FrLpu.Img) : KImg (wholeKView M L) :=
  ⟨img', x.tv, x.env, ConLecheX86.Hand.Compose.LpuKept.keptU x.kept x.kept.gen x.kept.walk f', x.hs⟩

/-- The pure part of the tier's cells, read off a memory that holds them. -/
theorem q_of_nc (T : TierI) (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat) {y : CcvI.WArgs (T.toCcvE K hlb hf cap) LpsE} {t : MachineData} {R : SepProp} {m : Mem 64}
    (h : m ⊨ (CcvI.namesConstsWR (T.toCcvE K hlb hf cap)).pre y t ∗ R) : CcvQ T y.S y.B y.d y.σ.core y.g.1 := by
  have h2 : m ⊨ ((⌜CcvQ T y.S y.B y.d y.σ.core y.g.1⌝ ∗ CcvCells T y.S y.B y.d y.g.1) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R := h
  rw [sepConj_assoc, sepConj_assoc] at h2
  exact ConLecheX86.Prove.F11.sat_pure (R := emp) (by rw [sepConj_emp]; exact h2)

set_option maxHeartbeats 1600000 in
/-- **`names_consts` at the environment-keeping tier.** -/
theorem names_tierE (M : LMap) (L : WholeLaws L2) (T : TierI) (hV : T.V = wholeKView M L) (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat) {l : Int64}
    (hALP : ∀ st ps h, K.allLPDefinedH st ps h = ConLecheX86.Model.allLPDefinedH st ps h) (h : (namesWholeC true M L2).Meets 0 l) : (CcvI.namesConstsWR (T.toCcvE K hlb hf cap)).Meets 0 l := by
  obtain ⟨V, Kc, I, I_eq, cn⟩ := T
  subst hV
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hsi, ⟨⟨j, hL, hat⟩, htop⟩, ⟨hlive, hdec⟩⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hB, hHs, hbl⟩, hSA⟩ := hacc
  have hq : CcvQ _ y.S y.B y.d y.σ.core y.g.1 := q_of_nc _ K hlb hf cap hsat
  have hrep := hq.1
  have hka := hq.2.1
  have hlo' : y.lo.toNat + 331776 ≤ y.g.1.lim.toNat := hlo
  have hneed' : y.lo.toNat + 2048 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hdi' : t.noMem.regs.rdi.toBitVec = y.d.b.bb + BitVec.ofNat 64 (8 * j) := by rw [hdi, hL]
  have hjK : j + lpsWords y.a.lps.length ≤ y.d.b.bw.length := Nat.le_trans hat.1 htop
  have hj : j ≤ y.d.b.bw.length := by omega
  have hsl : ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length = lpsWords y.a.lps.length := by rw [List.length_take, List.length_drop]; omega
  have hn : y.a.lps.length + 1 ≤ 2 * ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length := by rw [hsl]; unfold lpsWords; omega
  have hpl := pvOf_length hn
  have hnames : ConLecheX86.Prove.F9.Lp.names (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) = y.a.lps := by
    refine names_pv hn fun i hi => ?_
    rw [u32At_slice y.d.b.bw j (lpsWords y.a.lps.length) (i + 1) (by unfold lpsWords; omega)]
    exact hat.2.2 i hi
  have hps : ConLecheX86.Prove.F9.Lp.PsOK (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) := by
    refine psOK_pv hn ?_
    rw [u32At_slice y.d.b.bw j (lpsWords y.a.lps.length) 0 (by unfold lpsWords; omega)]
    exact hat.2.1
  have hblk : y.d.b.cells = (ConLecheX86.Prove.F9.pointsToWords32RO (y.d.b.bb + BitVec.ofNat 64 (8 * j)) (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) ∗
      ((y.d.b.bb ↦₆₄ᵣ* y.d.b.bw.take j) ∗ (((y.d.b.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length)) ↦₆₄ᵣ*
        (y.d.b.bw.drop j).drop (lpsWords y.a.lps.length)) ∗ ConLecheX86.Prove.F9.pointsToWords32RO (y.d.b.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (4 * (y.a.lps.length + 1)))
          (tailOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)))) := by
    show (y.d.b.bb ↦₆₄ᵣ* y.d.b.bw) = _
    rw [ConLecheX86.F2.Prove.F11.LpsTier.wordsRO3 y.d.b.bb y.d.b.bw j (lpsWords y.a.lps.length) hj, sliceRO_split _ _ y.a.lps.length hn]
    ac_rfl
  let w : WArgsN := ⟨y.S, y.B, y.g.1.fe, wimg (M := M) (L := L) y.g.1.x, y.σ.core, y.g.1.lim, y.lo, pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length, y.a.e⟩
  let Fr : SepProp := ConLecheX86.Prove.F7.FuelCell y.S y.g.1.φ ∗ (ConLecheX86.Prove.F7.TowerCell y.S false ∗ (ConLecheX86.Prove.F11.IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗
      (memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat) ∗ ((y.d.b.bb ↦₆₄ᵣ* y.d.b.bw.take j) ∗ (((y.d.b.bb + BitVec.ofNat 64 (8 * j) +
        BitVec.ofNat 64 (8 * ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length)) ↦₆₄ᵣ* (y.d.b.bw.drop j).drop (lpsWords y.a.lps.length)) ∗
          ConLecheX86.Prove.F9.pointsToWords32RO (y.d.b.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (4 * (y.a.lps.length + 1)))
            (tailOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length))))))
  have hres : ∀ s, (namesWholeC true M L2).res w t.noMem s → (CcvI.namesConstsWR ((⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI).toCcvE K hlb hf cap)).res y t.noMem s := fun _ _ => trivial
  have hend : ∀ a s, (namesWholeC true M L2).ends w t.noMem a s → (CcvI.namesConstsWR ((⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI).toCcvE K hlb hf cap)).ends y t.noMem a s := fun _ _ he => he
  refine ⟨w, Fr, ?_, ?_, ?_, ?_, hres, hend⟩
  ·
    show (⌜_⌝ ∗ (WholeCells M y.S y.B (wimg (M := M) (L := L) y.g.1.x) ∗ (((y.S + 56#64) ↦₆₄ y.g.1.lim) ∗ (ConLecheX86.Prove.F7.FuelCell y.S y.g.1.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false)) ∗
      (ConLecheX86.Prove.F11.IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗ (y.d.b.cells ∗ memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat))))) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      WCells true M _ (wimg (M := M) (L := L) y.g.1.x) t.noMem.regs.rdi.toBitVec _ ∗ _
    rw [sepConj_assoc, hdi', hblk]
    refine pure_elim fun _ => ?_
    unfold WCells lst
    simp only [ite_true, w, Fr]
    exact Entails.of_eq (by ac_rfl)
  · exact ⟨h14, h15, hsi, hrep, hdec, hps, by show y.lo.toNat + 80 ≤ y.g.1.lim.toNat; omega, by show y.lo.toNat + 80 ≤ _; omega⟩
  · refine ⟨⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.2⟩, hSA, ?_⟩
    show RdOK t.noMem.regs.rdi.toBitVec (4 * (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length).length)
    rw [hdi', hpl]
    exact hbl.sub (8 * j) _ (by unfold lpsWords at hjK; omega)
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
    have hsame : FrLpu.Same y.g.1.x.kept.mem.fr.lpu f' := hsame
    have hfw : ConLecheX86.F2.Prove.Kept.Fresh.FreshWords y.σ.core.store y.g.1.x.img img' := hfw
    have hst : st' = { y.σ.core.store with res := st'.res } := hst
    have hsay : NcStore y.g.1.fe y.σ.core.store (ConLecheX86.Prove.F9.Lp.names (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)) y.a.e b st' := hsay
    rw [hnames] at hsay
    have hext : y.σ.core.store.Ext st' := by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
    have hkrep : KRep (wholeKView M L) y.g.1.fe (kimg (M := M) (L := L) y.g.1.x img' f') { y.σ.core with store := st' } := hrep'
    have hhot : img' = { y.g.1.x.img with us := img'.us } := hfw.1
    have hgeom : KGeom (wholeKView M L) y.g.1.x (kimg (M := M) (L := L) y.g.1.x img' f') := by
      refine ⟨⟨hfw.2.1, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.Hand.Compose.LpuKept.memSame_U hsame⟩⟩
      · show y.g.1.x.img.top ≤ img'.top
        rw [hhot]
        exact Nat.le_refl _
      · show (img'.tapp.base = _ ∧ _) ∧ img'.fl = _ ∧ img'.old = _
        rw [hhot]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    let g' : CcvG (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI) := { y.g.1 with x := kimg (M := M) (L := L) y.g.1.x img' f' }
    let σ' : DS (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI).core := { y.σ with core := { y.σ.core with store := st' } }
    have hrepat := repAt_step (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI) hrep hkrep hgeom.1 hlive.2
    have hqw : CcvQ (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI) y.S y.B y.d σ'.core g' :=
      ⟨hkrep, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeom, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
    have hsays : NcSays (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI).core K y.g.1.fe y.a.lps y.a.e y.σ b σ' :=
      ncSays_of hALP (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hdec hsay
    have hgrow : ((⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI).toCcvE K hlb hf cap).Grows y.σ y.g σ' ⟨g', y.g.2⟩ :=
      ⟨⟨hext, IGeom.of_kgeom (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI) hgeom, Nat.le_refl _, ConLecheX86.F2.Compose.Bridge.KeptMark.kpads_of_freshW hst hfw.2, rfl, rfl, fun _ => hrepat⟩, rfl⟩
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_ (sepExists_intro ((σ', ⟨g', y.g.2⟩) : DS (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI).core × CcvGT (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI)))
    refine entails_trans ?_ (pure_intro ⟨hsays, resZ_of_toNat hax, hgrow⟩)
    show WCells true M _ (ncImg (wimg (M := M) (L := L) y.g.1.x) img' f') t.noMem.regs.rdi.toBitVec _ ∗ _ ⊢
      (⌜CcvQ (⟨wholeKView M L, Kc, I, I_eq, cn⟩ : TierI) y.S y.B y.d σ'.core g'⌝ ∗ (WholeCells M y.S y.B (ncImg (wimg (M := M) (L := L) y.g.1.x) img' f') ∗ (((y.S + 56#64) ↦₆₄ y.g.1.lim) ∗
        (ConLecheX86.Prove.F7.FuelCell y.S y.g.1.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false)) ∗ (ConLecheX86.Prove.F11.IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗ (y.d.b.cells ∗
          memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat))))) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [sepConj_assoc, hdi', hblk]
    refine entails_trans ?_ (pure_intro hqw)
    unfold WCells lst
    simp only [ite_true, w, Fr]
    exact Entails.of_eq (by ac_rfl)

/-- **`names_consts` at the plain tier**: the same call, with less said of the layout after it. -/
theorem names_tierR {T : TierI} (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat) {l : Int64} (h : (CcvI.namesConstsWR (T.toCcvE K hlb hf cap)).Meets 0 l) :
    (CcvI.namesConstsWR (T.toCcvR K hlb hf cap)).Meets 0 l := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h fun y t _ _ hargs hacc _ =>
    ⟨⟨y.S, y.B, y.d, y.σ, y.g, y.lo, y.a⟩, emp, ?_, hargs, hacc, fun s _ => ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    exact entails_refl _
  · rw [sepConj_emp]
    show (∃∗ b : Bool, ∃∗ p : DS T.core × CcvGT T, _) ⊢ _
    refine sepExists_elim fun b => sepExists_elim fun p => pure_elim fun hφ => ?_
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_ (sepExists_intro p)
    exact pure_intro ⟨hφ.1, hφ.2.1, hφ.2.2.1⟩

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
