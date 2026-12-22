import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.MakerK
import ConLecheX86.F2.Compose.Bridge.KnotArmsPc
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open ConLecheX86.Model
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.MakerKM

variable [X86WP.XHost]

/-- The knot's view over the map with the environment boundary is the view over the map. -/
theorem kv_wholeM (M : LMap) {L2 : Lim2} (WL : WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL) =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL := rfl

/-! ## The makers over the map -/

section Makers

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.View
open ConLecheX86.Prove.F7 (KSig KnotWords fuelTop cacheWords)
open ConLecheX86.Prove.F11 (resName)
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.MakerK (storeStep_of_intern ext_of_intern runW_of intern_of)

/-- **A childless T_GEN maker in the knot form** at the whole view over the map `M`, second form. -/
theorem mk0K_of_mk0CM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (V : KView) (hV : V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (v : Node)
    (hbv : ∀ i, v ≠ .e (.bvar i)) (hk : ∀ st : Store, st.KidsOK v) (hfw : ∀ w ∈ cacheWords v, w ∈ freshW v)
    {α : Type} (sig : KSig α Handle) (m : α → EnvV → Bool → RM Handle) (n : Nat)
    (hm : ∀ (a : α) (fe : EnvV) (e : Bool) (σ : RState) (h : Handle) (st' : Store),
      σ.store.intern2 v = some (h, st') → m a fe e σ = .ok (h, { σ with store := st' }))
    (hres : ∀ (σ : RState) (h : Handle) (st' : Store) (s : MachineData), σ.store.WF →
      σ.store.intern2 v = some (h, st') → s.regs.rax.toBitVec.toNat = h → sig.res h { σ with store := st' } s)
    {d : Nat} {e : Int64} (hd : d ≤ sig.need) (hc : (ConLecheX86.F2.Prove.F10.Mk0.mk0C v).Meets d e) :
    (rmC V sig m n).Meets 0 e := by
  subst hV
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area hc) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, -, hrep, -, -, -, hlo⟩ := hargs
  obtain ⟨hso, ⟨hbv0, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨-, hga⟩, -, -, -⟩, -, harea⟩ := hacc
  refine ⟨(⟨y.σ.store, y.x.img, y.x.tv.gen⟩, y.lo),
    (BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a,
    ?_, ⟨⟨hso, hgen, hpay⟩, Nat.le_trans (Nat.add_le_add_left hd _) hlo⟩, ⟨?_, harea⟩, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  ·
    show _ ⊢ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
      GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  ·
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  ·
    intro s
    show (GenMadePost2 _ _ _ (freshW v) _ _ s ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    rw [sepConj_assoc]
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm', hso', hgo', hpo', hgr, hgb, hgl, hf, _⟩ => ?_
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern hso (hk _) hm' (fun w hw => hf w (hfw w hw)) hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨hm y.a y.fe y.e y.σ _ _ hm', hres y.σ _ _ s hso.wf hm' rfl,
      ⟨hso', ⟨hbv0.of_intern2 hso.wf hbv hm', hgo', hpo'⟩, L.env_step henv hso hext hstep,
        L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
    rw [h14, h15]
    show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
    xentU

theorem mkNAnonK_of_mkNAnonCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) {d : Nat}
    {e : Int64} (hd : d ≤ nd) (hc : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets d e) :
    (ConLecheX86.F2.Prove.F11.mkNAnonK T nd).Meets 0 e := by
  unfold ConLecheX86.F2.Prove.F11.mkNAnonK
  exact mk0K_of_mk0CM M L T.V hV (.n .anonymous) (fun _ h => by cases h) (fun _ => trivial)
    (fun w hw => by rw [show freshW (.n .anonymous) = [2] from rfl]; exact hw)
    (α := Unit) { regs := fun _ _ _ => True, res := resName, need := nd }
    (fun _ _ _ => ConLecheX86.Model.Red.runW (·.mkNAnon2)) fuelTop
    (fun _ _ _ _ _ _ hint => runW_of hint)
    (fun _ _ _ _ hwf hint hr => ⟨hr, by
      show (Store.decodeN _ _).isSome = true
      rw [(ConLecheX86.Link.mkNAnon2_spec hwf hint).2.2]; rfl⟩) hd hc

theorem mkLZeroK_of_mkLZeroCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) {d : Nat}
    {e : Int64} (hd : d ≤ nd) (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d e) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nd).Meets 0 e := by
  unfold ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK
  exact mk0K_of_mk0CM M L T.V hV (.l .zero) (fun _ h => by cases h) (fun _ => trivial)
    (fun w hw => by rw [show freshW (.l .zero) = [2] from rfl]; exact hw)
    (α := ConLecheX86.Prove.F11.Leaf.U0)
    { regs := fun _ _ _ => True, res := ConLecheX86.Prove.F11.Leaf.resLv, need := nd }
    (fun _ _ _ => @ConLecheX86.Model.Ind.zeroLevelF2 RState T.I) fuelTop
    (fun _ _ _ _ _ _ hint => intern_of T rfl hint)
    (fun _ _ _ _ hwf hint hr => ⟨hr, by
      show (Store.viewL? _ _).isSome = true
      rw [ConLecheX86.Link.viewL_of_node
        (ConLecheX86.Link.intern2_spec (v := .l .zero) hwf trivial hint).2.2.1]; rfl⟩) hd hc

theorem mkNAnonI_of_mkNAnonCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {α : Type}
    (res : Handle → RState → MachineData → Prop)
    (hres : ∀ (h : Handle) (σ' : RState) (s : MachineData), s.regs.rax.toBitVec.toNat = h →
      (σ'.store.decodeN h).isSome → res h σ' s)
    (nd : Nat) {d : Nat} {e : Int64} (hd : d ≤ nd) (hc : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets d e) :
    (rmC T.V { regs := fun (_ : RState) (_ : α) (_ : MachineData) => True, res := res, need := nd }
      (fun _ _ _ => @ConLecheX86.Model.Ind.internNNodeF2 RState T.I .anonymous) fuelTop).Meets 0 e :=
  mk0K_of_mk0CM M L T.V hV (.n .anonymous) (fun _ h => by cases h) (fun _ => trivial)
    (fun w hw => by rw [show freshW (.n .anonymous) = [2] from rfl]; exact hw) _ _ _
    (fun _ _ _ _ _ _ hint => intern_of T rfl hint)
    (fun _ _ _ _ hwf hint hr => hres _ _ _ hr (by
      show (Store.decodeN _ _).isSome = true
      rw [(ConLecheX86.Link.mkNAnon2_spec hwf hint).2.2]; rfl)) hd hc

theorem lzK_of_nativeM (M : LMap) {L2 : Lim2} (WL : WholeLaws L2) {d : Nat} {l : Int64}
    (hd : d ≤ ConLecheX86.F2.Prove.F9.Arms.calleeNeed) (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d l) :
    (rmC (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL))
      ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzSig ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzM fuelTop).Meets 0 l :=
  mk0K_of_mk0CM M WL (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL))
    (kv_wholeM M WL) (.l .zero) (fun _ h => by cases h) (fun _ => trivial)
    (fun w hw => by rw [show freshW (.l .zero) = [2] from rfl]; exact hw)
    ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzSig ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzM fuelTop
    (fun _ _ _ _ _ _ hint => runW_of hint)
    (fun _ _ _ _ hwf hint hr => ⟨hr, (ConLecheX86.Link.intern2_spec (v := .l .zero) hwf trivial hint).2.2.1⟩) hd hc

end Makers

end ConLecheX86.F2.Compose.Bridge.MakerKM
