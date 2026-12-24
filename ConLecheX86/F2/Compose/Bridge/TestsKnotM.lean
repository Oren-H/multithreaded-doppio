import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.LitKnot
import ConLecheX86.F2.Prove.Env.LitGroupTest
import ConLecheX86.F2.Prove.Env.TestModelSlots
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.View.LitView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.Env.Tests
open ConLecheX86.F2.Prove.F7 (KArgs KImg KRep KCells KPadsKept rmC)

namespace ConLecheX86.F2.Compose.Bridge.TestsKnotM

variable [XHost]

/-- The knot's view over the whole state at the map. -/
abbrev KV (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.View.WholeM.wholeKView M L

/-- The ghost of a test at a call in the knot. -/
def exOf {M : LMap} {L2 : Lim2} {L : ConLecheX86.F2.Prove.View.WholeLaws L2} {α : Type} (c : KArgs (KV M L) α) : EX :=
  ⟨c.σ.store, c.x.img, c.fe, c.x.env, c.x.hs, c.φ, c.lim, c.lo⟩

omit [XHost] in
/-- The knot's memory at a call of a test, reassociated. -/
theorem ac_test (A T E H K LM F TW M : SepProp) :
    (A ∗ T ∗ E ∗ H ∗ K) ∗ ((LM ∗ F ∗ TW) ∗ emp ∗ M) = ((A ∗ E ∗ F ∗ LM ∗ H) ∗ M) ∗ (T ∗ K ∗ TW) := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-- **The knot's memory is a test's memory beside the frame.** -/
theorem cells_test (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {α : Type}
    (c : KArgs (KV M L) α) (S B : BitVec 64) (hS : S = c.S) (hB : B = c.B) (φ : Nat) (Mem : SepProp) :
    KCells (KV M L) c.S c.B c.x ∗ ConLecheX86.Prove.F7.KnotWords c.S c.lim φ c.e ∗ emp ∗ Mem =
      (ECells B S (exOf c) φ ∗ Mem) ∗
        ((KV M L).T.cells c.S c.x.tv ∗ (KV M L).keptCells c.S c.B c.x.kept ∗ ConLecheX86.Prove.F7.TowerCell c.S c.e) := by
  rw [hS, hB]
  have hEnv : (KV M L).envCells c.S c.B c.x.env = ConLecheX86.Prove.Env.EnvCells c.S c.x.env := rfl
  unfold KCells ConLecheX86.Prove.F7.KnotWords ECells ConLecheX86.Prove.F9.PinsB.HCells
  rw [hEnv, ConLecheX86.Compose.Bridge.LitKnot.words32_eq]
  exact ac_test _ _ _ _ _ _ _ _ _

/-- **A test's contract gives its knot form**: the test's registers follow from the knot's (`hregs`), and the model's run
answers what the test answers, the state unchanged (`hm`). -/
theorem knot_of_eC (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {α β : Type} {sig : ESig β}
    {m : EX → β → Bool} {regs : RState → α → MachineData → Prop} {model : α → EnvV → Bool → RM Bool} {nd : Nat}
    {entry : Int64} (g : KArgs (KV M L) α → β) (h : (eC sig m).Meets 0 entry)
    (hregs : ∀ (c : KArgs (KV M L) α) (t : MachineData), KRep (KV M L) c.fe c.x c.σ → regs c.σ c.a t →
      sig.regs (exOf c) (g c) t)
    (hnd : sig.need ≤ nd)
    (hm : ∀ c : KArgs (KV M L) α, KRep (KV M L) c.fe c.x c.σ → model c.a c.fe c.e c.σ = .ok (m (exOf c) (g c), c.σ)) :
    (rmC (KV M L) { regs := regs, res := ConLecheX86.Prove.F7.resB, need := nd } model
      ConLecheX86.Prove.F7.fuelTop).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, hrg, hrep, hφn, hφt, hslack, hroom⟩ := hargs
  have hrep' := hrep
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep'
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, -, harea⟩ := hacc
  have hlen : y.x.hs.length = 4096 := hh.bi.1
  refine ⟨(⟨exOf y, g y⟩ : EArgs β), (KV M L).T.cells y.S y.x.tv ∗ (KV M L).keptCells y.S y.B y.x.kept ∗
    ConLecheX86.Prove.F7.TowerCell y.S y.e, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · exact Entails.of_eq (cells_test M L y _ _ h14 h15 y.φ _)
  · have hf64 : y.φ < 2 ^ 64 := Nat.lt_of_le_of_lt hφt (by simp only [ConLecheX86.Prove.F7.fuelTop]; omega)
    exact ⟨hregs y _ hrep hrg, ⟨hso, henv.rep, hlen, hf64, hslack⟩, Nat.le_trans (Nat.add_le_add_left hnd _) hroom⟩
  · show EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec (exOf y) ∧ _
    rw [h14, h15]
    exact ⟨⟨hsa, hea, by simpa [hlen] using hra⟩, harea⟩
  · intro s hres
    show (∃∗ f' : Nat, _) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine Entails.sepExists_elim fun f' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hf' => ?_
    refine Entails.sepExists_right (m (exOf y) (g y))
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right f' ?_)))
    refine entails_trans ?_ (pure_intro ⟨hm y hrep, ?_, hrep,
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, (KV M L).tGeom_refl _, rfl, rfl, (KV M L).keptGeom_refl _⟩,
      Store.Ext.refl _, hf', KPadsKept.refl _ _⟩)
    · exact Entails.of_eq (cells_test M L y _ _ h14 h15 f' _).symm
    · show ConLecheX86.Prove.F7.resB _ y.σ s
      unfold ConLecheX86.Prove.F7.resB
      have hr : s.regs.rax.toBitVec = if m (exOf y) (g y) then 1#64 else 0#64 := hres
      rw [hr]
      cases m (exOf y) (g y) <;> rfl

/-! ## What the slots of the H area hold, at a state of the knot -/

omit [XHost] in
/-- The slot of a well-known name is its handle in the view, a name node. -/
theorem slot_name {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (hh : ConLecheX86.Prove.View.HOKW fe st hs) (k : WkN) :
    (hs.getD k.idx 0#32).toNat = fe.wk.get k ∧ ∃ v, st.node? (hs.getD k.idx 0#32).toNat = some (.n v) := by
  have h := (hh.wk k).2
  refine ⟨h, ?_⟩
  rw [h]
  exact node_of_decodeN (hh.wkOK k)

/-! ## The table tests -/

/-- **`str_table_ok` in the knot form.** -/
theorem strTableK_of_eC (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat} (hnd : 16 ≤ nd)
    {entry : Int64} (h : strTableC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F7.strTableK (KV M L) nd).Meets 0 entry := by
  refine knot_of_eC M L (fun _ => ()) h ?_ hnd ?_
  · intro c t hrep _
    have hh : ConLecheX86.Prove.View.HOKW c.fe c.σ.store c.x.hs := hrep.2.2.2.1
    exact ⟨(slot_name hh .stringName).2, (slot_name hh .stringOfByteArrayName).2⟩
  · intro c hrep
    have hh : ConLecheX86.Prove.View.HOKW c.fe c.σ.store c.x.hs := hrep.2.2.2.1
    have h1 : (c.x.hs.getD 16 0#32).toNat = c.fe.wk.get .stringName := (slot_name hh .stringName).1
    have h2 : (c.x.hs.getD 100 0#32).toNat = c.fe.wk.get .stringOfByteArrayName :=
      (slot_name hh .stringOfByteArrayName).1
    show EnvV.strTableH c.fe c.σ = .ok (tableM c.σ.store c.fe (c.x.hs.getD 16 0#32).toNat 1 (c.x.hs.getD 100 0#32).toNat 2,
      c.σ)
    rw [h1, h2]; rfl

/-- **`byte_table_ok` in the knot form.** -/
theorem byteTableK_of_eC (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat} (hnd : 16 ≤ nd)
    {entry : Int64} (h : byteTableC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F7.byteTableK (KV M L) nd).Meets 0 entry := by
  refine knot_of_eC M L (fun _ => ()) h ?_ hnd ?_
  · intro c t hrep _
    have hh : ConLecheX86.Prove.View.HOKW c.fe c.σ.store c.x.hs := hrep.2.2.2.1
    exact ⟨(slot_name hh .byteArrayName).2, (slot_name hh .byteArrayMkName).2⟩
  · intro c hrep
    have hh : ConLecheX86.Prove.View.HOKW c.fe c.σ.store c.x.hs := hrep.2.2.2.1
    have h1 : (c.x.hs.getD 94 0#32).toNat = c.fe.wk.get .byteArrayName := (slot_name hh .byteArrayName).1
    have h2 : (c.x.hs.getD 95 0#32).toNat = c.fe.wk.get .byteArrayMkName := (slot_name hh .byteArrayMkName).1
    show EnvV.byteTableH c.fe c.σ = .ok (tableM c.σ.store c.fe (c.x.hs.getD 94 0#32).toNat 0 (c.x.hs.getD 95 0#32).toNat 1,
      c.σ)
    rw [h1, h2]; rfl

/-! ## The guard of the old string-literal rule -/

section Run

omit [XHost]
open ConLeche ConLecheX86.Link ConLecheX86.F2.Prove.F7.Slc

/-- The type `List.{0} Char → String` is interned without a change where the store holds it. -/
theorem ofListTy_hit {s : RState} (hwf : s.store.WF) {h : Handle}
    (hd : s.store.decodeE h = some (.forallE listCharTy (.const stringName []))) :
    (Red.ofListTyHF2).run s = .ok (h, s) := by
  obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_forallE_inv hd
  unfold listCharTy at hty
  obtain ⟨f, a, -, -, -, hf, ha⟩ := decodeE_app_inv hty
  unfold Red.ofListTyHF2
  refine run_bind_eq (constZ_hit hwf hf) ?_
  refine run_bind_eq (const0_hit hwf ha) ?_
  refine run_bind_eq (mkApp_hit hwf hf ha hty) ?_
  refine run_bind_eq (const0_hit hwf hb) ?_
  exact mkE_hit hwf (node?_of_viewE hv)

/-- The type `Nat → Char` is interned without a change where the store holds it. -/
theorem charOfNatTy_hit {s : RState} (hwf : s.store.WF) {h : Handle}
    (hd : s.store.decodeE h = some (.forallE (.const natName []) (.const charName []))) :
    (Red.charOfNatTyHF2).run s = .ok (h, s) := by
  obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_forallE_inv hd
  unfold Red.charOfNatTyHF2
  refine run_bind_eq (const0_hit hwf hty) ?_
  refine run_bind_eq (const0_hit hwf hb) ?_
  exact mkE_hit hwf (node?_of_viewE hv)

/-- The type `Sort 1` is interned without a change where the store holds it. -/
theorem sortOne_hit {s : RState} (hwf : s.store.WF) {h : Handle}
    (hd : s.store.decodeE h = some (.sort (.succ .zero))) : (Red.sortOneHF2).run s = .ok (h, s) := by
  obtain ⟨u, hv, -, hu⟩ := decodeE_sort_inv hd
  obtain ⟨z, hvu, -, hz⟩ := decodeL_inv hu
  have hvz : s.store.viewL? z = some .zero := decodeL_inv hz
  unfold Red.sortOneHF2
  refine run_bind_eq (runW_hit (f := fun st => st.mkLZero2) (intern_hit hwf (node?_of_viewL hvz))) ?_
  refine run_bind_eq (runW_hit (f := fun st => st.mkLSucc2 z) (intern_hit hwf (node?_of_viewL hvu))) ?_
  exact mkE_hit hwf (node?_of_viewE hv)

/-- **The run of the model's guard**: the state is unchanged, and the answer is that of the test over the slots. -/
theorem ofListOn_run {s : RState} {fe : EnvV} {hs : List (BitVec 32)} (hwf : s.store.WF)
    (hh : ConLecheX86.Prove.View.HOKW fe s.store hs) :
    Red.ofListOnHF2 fe s = .ok (ofListM s.store fe (slotM hs 16) (slotM hs 100) (slotM hs 17) (slotM hs 22) (slotM hs 21)
      (slotM hs 76) (slotM hs 75) (slotM hs 73), s) := by
  have hbi : ConLecheX86.Prove.F9.Pin.PinsOK s.store hs := hh.bi
  have h16 : slotM hs 16 = fe.wk.get .stringName := (slot_name hh .stringName).1
  have h100 : slotM hs 100 = fe.wk.get .stringOfByteArrayName := (slot_name hh .stringOfByteArrayName).1
  have h17 : slotM hs 17 = fe.wk.get .stringOfListName := (slot_name hh .stringOfListName).1
  have h22 : slotM hs 22 = fe.wk.get .charOfNatName := (slot_name hh .charOfNatName).1
  have h21 : slotM hs 21 = fe.wk.get .charName := (slot_name hh .charName).1
  have e : ofListM s.store fe (slotM hs 16) (slotM hs 100) (slotM hs 17) (slotM hs 22) (slotM hs 21) (slotM hs 76)
      (slotM hs 75) (slotM hs 73) =
      (strTableOkH s.store fe && storedShapeH s.store fe true (fe.wk.get .stringOfListName) (slotM hs 76) &&
        storedShapeH s.store fe true (fe.wk.get .charOfNatName) (slotM hs 75) &&
        storedShapeH s.store fe false (fe.wk.get .charName) (slotM hs 73)) := by
    unfold ofListM
    rw [tableM_litTableOkH, shapeM_defn, shapeM_defn, shapeM_any, h16, h100, h17, h22, h21]; rfl
  rw [e]
  show (Red.ofListOnHF2 fe).run s = _
  unfold Red.ofListOnHF2
  refine run_bind_eq (x := get) (a := s) rfl ?_
  cases h1 : strTableOkH s.store fe with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    refine run_bind_eq (ofListTy_hit hwf (slot_tyOfList hbi)) ?_
    refine run_bind_eq (x := get) (a := s) rfl ?_
    cases h2 : storedShapeH s.store fe true (fe.wk.get .stringOfListName) (slotM hs 76) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      refine run_bind_eq (charOfNatTy_hit hwf (slot_tyCharOfNat hbi)) ?_
      refine run_bind_eq (x := get) (a := s) rfl ?_
      cases h3 : storedShapeH s.store fe true (fe.wk.get .charOfNatName) (slotM hs 75) with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        refine run_bind_eq (sortOne_hit hwf (slot_tyType hbi)) ?_
        exact run_bind_eq (x := get) (a := s) rfl rfl

end Run

/-- **`of_list_on` in the knot form.** -/
theorem ofListOnK_of_eC (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat} (hnd : 48 ≤ nd)
    {entry : Int64} (h : ofListC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F7.ofListOnK (KV M L) nd).Meets 0 entry := by
  refine knot_of_eC M L (fun _ => ()) h ?_ hnd ?_
  · intro c t hrep _ i hi
    have hh : ConLecheX86.Prove.View.HOKW c.fe c.σ.store c.x.hs := hrep.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact (slot_name hh .stringName).2
    · exact (slot_name hh .stringOfByteArrayName).2
    · exact (slot_name hh .stringOfListName).2
    · exact (slot_name hh .charOfNatName).2
    · exact (slot_name hh .charName).2
  · intro c hrep
    exact ofListOn_run hrep.1.wf2.toWF hrep.2.2.2.1

end ConLecheX86.F2.Compose.Bridge.TestsKnotM
