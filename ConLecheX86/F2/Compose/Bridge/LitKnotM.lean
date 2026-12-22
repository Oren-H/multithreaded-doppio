import ConLecheX86.F2.Compose.Bridge.LitKnot
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.LitKnotM

variable [XHost]

/-! ## The kept cells with `S_LIT_RES` split off, at the map -/

set_option maxRecDepth 20000 in
/-- **`WholeM.keptCellsW M` is the literal word and a rest**. -/
theorem keptCellsWM_lit_ex (M : LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ∃ R, ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (LitCell S k.lr ∗ R) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
  exact ⟨_, ConLecheX86.Compose.Bridge.LitKnot.sep_fourth_front _ _ _ _ _⟩

/-! ## The frame and the cells of the call, at the map -/

/-- **The frame** of the call to `litOkC` at the map. -/
def litFrameM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (S : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (lim : BitVec 64)
    (e : Bool) (R : SepProp) : SepProp :=
  ((ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells S x.tv ∗ R) ∗
    (ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.TowerCell S e)

set_option maxRecDepth 20000 in
/-- **The knot's memory at the map is `lit_ok`'s memory beside the frame.** -/
theorem cells_splitM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B S' B' : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (lim : BitVec 64)
    (φ : Nat) (e : Bool) (Mem R : SepProp) (a : ConLecheX86.F2.Prove.F7.LitC.Args)
    (hR : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B x.kept = (LitCell S x.kept.lr ∗ R))
    (hS : S' = S) (hB : B' = B)
    (him : a.img = x.img) (hae : a.e = x.env) (hlr : a.lr = x.kept.lr) (hhs : a.hs = x.hs) :
    ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x ∗
        ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ Mem
      = (ConLecheX86.F2.Prove.F7.LitC.Cells B' S' a φ ∗ Mem) ∗ litFrameM M L S x lim e R := by
  rw [hS, hB]
  have hKept : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells S B x.kept =
      (LitCell S x.kept.lr ∗ R) := hR
  have hEnv : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells S B x.env =
      ConLecheX86.Prove.Env.EnvCells S x.env := rfl
  unfold ConLecheX86.F2.Prove.F7.KCells ConLecheX86.Prove.F7.KnotWords ConLecheX86.F2.Prove.F7.LitC.Cells
    litFrameM
  rw [hKept, hEnv, ConLecheX86.Compose.Bridge.LitKnot.words32_eq, him, hae, hlr, hhs]
  exact ConLecheX86.Compose.Bridge.LitKnot.ac_eq (StoreCells2 B S x.img)
    ((ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells S x.tv)
    (ConLecheX86.Prove.Env.EnvCells S x.env) (X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs)
    (LitCell S x.kept.lr) R
    (ConLecheX86.Prove.F7.LimitCell S lim) (ConLecheX86.Prove.F7.FuelCell S φ)
    (ConLecheX86.Prove.F7.TowerCell S e) Mem

/-! ## The lift -/

set_option maxRecDepth 20000 in
theorem litOkK_of_litOkCM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hnameH : ∀ {s : RState} {n : ConLeche.Name} {h : Handle}, s.store.WF → s.store.decodeN h = some n →
      (Red.nameHF2 n).run s = .ok (h, s))
    (hbasis : ∀ (fe : EnvV) (img : StoreImg2) (k : ConLecheX86.F2.Prove.View.KeptW) (σ : RState),
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ →
        ConLecheX86.Prove.View.LitBasisWk σ.store fe k.lr)
    {entry : Int64} (h : ConLecheX86.F2.Prove.F7.LitOk.litOkC.Meets 16 entry) {nd : Nat} (hnd : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.litOkK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hmask⟩, hrep, hφn, hφt, hslack, hroom⟩ := hargs
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, -, harea⟩ := hacc
  have hlen : y.x.hs.length = 4096 := hh.bi.1
  have hwf : y.σ.store.WF2 := hso.wf2
  have hnames : ConLecheX86.Prove.F7.LitOk.NamesAt y.σ.store y.x.hs (ConLecheX86.Prove.F7.LitOk.slotsOf y.a.v) :=
    ConLecheX86.Prove.View.namesAt_slotsOf_of_hOKW hh y.a.v
  have hbas : ConLecheX86.Prove.F7.LitOk.LitBasis y.σ.store y.fe y.x.kept.lr y.x.hs :=
    ConLecheX86.Prove.View.litBasis_of_wk hh (hbasis y.fe y.x.img y.x.kept y.σ hkept)
  obtain ⟨R, hR⟩ := keptCellsWM_lit_ex M y.S y.B y.x.kept
  refine ⟨((⟨⟨y.σ.store, y.fe, y.x.img, y.x.env, y.φ, y.x.kept.lr, y.x.hs⟩, y.a.v⟩ :
      ConLecheX86.F2.Prove.F7.LitOk.MArgs), y.lo),
    litFrameM M L y.S y.x y.lim y.e R, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he.1⟩
  · exact Entails.of_eq (cells_splitM M L y.S y.B t.regs.r14.toBitVec t.regs.r15.toBitVec
      y.x y.lim y.φ y.e _ R _ hR h14 h15 rfl rfl rfl rfl)
  · have hf64 : y.φ < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hφt (by simp only [ConLecheX86.Prove.F7.fuelTop]; omega)
    have hlo16 : y.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat :=
      Nat.le_trans (Nat.add_le_add_left hnd _) hroom
    exact ⟨⟨⟨hso, henv.rep, hf64, hlen, hbas⟩, hmask, hdi, hnames⟩, hlo16⟩
  · show (StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ _ ∧ _) ∧ _
    rw [h14, h15]
    exact ⟨⟨hsa, hea, by simpa [hlen] using hra⟩, harea⟩
  · intro s hres
    show ((∃∗ f' : Nat, _) ∗ _) ∗ _ ⊢ _
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun f' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hf' => ?_
    refine Entails.sepExists_right
      (ConLecheX86.Prove.F7.LitOk.found y.σ.store y.fe y.x.hs (ConLecheX86.Prove.F7.LitOk.slotsOf y.a.v))
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right f' ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ?_, ⟨hso, htok, henv, hh, hkept⟩,
      ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).tGeom_refl _, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      Store.Ext.refl _, hf', ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩)
    · refine Entails.of_eq ?_
      rw [← sepConj_assoc]
      exact (cells_splitM M L y.S y.B t.regs.r14.toBitVec t.regs.r15.toBitVec
        y.x y.lim f' y.e _ R _ hR h14 h15 rfl rfl rfl rfl).symm
    · show ConLecheX86.F2.Prove.F7.litOkM y.a y.fe y.e y.σ = _
      have hw : ∀ k : WkN, ConLecheX86.Prove.F7.LitOk.slotH y.x.hs k.idx = y.fe.wk.get k := fun k => (hh.wk k).2
      unfold ConLecheX86.F2.Prove.F7.litOkM
      rcases hmask with hm | hm | hm <;> rw [hm] at hnames ⊢
      · exact ConLecheX86.F2.Compose.Bridge.LitKnot.natLitHF2_run hnameH hwf.toWF hnames
      · exact ConLecheX86.Prove.F7.LitOk.strLitH_run hw
      · exact ConLecheX86.Prove.F7.LitOk.byteLitH_run hw
    · show ConLecheX86.Prove.F7.resB _ y.σ s
      unfold ConLecheX86.Prove.F7.resB
      rw [hres]
      cases ConLecheX86.Prove.F7.LitOk.found y.σ.store y.fe y.x.hs (ConLecheX86.Prove.F7.LitOk.slotsOf y.a.v) <;> simp

/-! ## What the whole view over the map supplies to the bridges -/

omit [XHost] in
/-- **B28's `hbasis` at the map**: `KeptMore M`'s `lit` field. -/
theorem litBasisWk_of_keptOKWM (M : LMap) {L2 : Lim2} :
    ∀ (fe : EnvV) (img : StoreImg2) (k : ConLecheX86.F2.Prove.View.KeptW) (σ : RState),
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ →
        ConLecheX86.Prove.View.LitBasisWk σ.store fe k.lr :=
  fun _ _ _ _ hk => hk.2.lit.1

/-- **`hL` of the two maker bridges at the map**: the knot's image representation carries the kept part, whose
`lit` field is the flags fact. -/
theorem litResOK_of_kRepM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ConLecheX86.Prove.Store.LitResOK σ.store x.kept.lr :=
  fun _ _ _ h => h.2.2.2.2.2.lit.2

end ConLecheX86.F2.Compose.Bridge.LitKnotM
