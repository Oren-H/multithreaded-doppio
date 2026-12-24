import ConLecheX86.F2.Compose.Bridge.LitKnotM
import ConLecheX86.F2.Prove.F7.ByteLit.Callees
import ConLecheX86.F2.Prove.F7.ByteLit.LitStored

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.LitStoredKM

open ConLecheX86.F2.Compose.Bridge.LitKnotM

variable [XHost]

/-- The ghost of a call: `lit_ok`'s, the literal's node and its word 1. -/
structure LArgs where
  x : ConLecheX86.F2.Prove.F7.LitC.Args
  h : Nat
  w : Nat

/-- `litStoredX` with the node and its word as ghost values: the form that the knot's bridge refines. -/
def litStoredC : Contract LArgs where
  pre c t := (ConLecheX86.F2.Prove.F7.LitC.litStoredX c.h c.w).pre c.x t
  args c t := (ConLecheX86.F2.Prove.F7.LitC.litStoredX c.h c.w).args c.x t
  acc c t := (ConLecheX86.F2.Prove.F7.LitC.litStoredX c.h c.w).acc c.x t
  post c t s := (ConLecheX86.F2.Prove.F7.LitC.litStoredX c.h c.w).post c.x t s
  res c t s := (ConLecheX86.F2.Prove.F7.LitC.litStoredX c.h c.w).res c.x t s
  ends c t a s := (ConLecheX86.F2.Prove.F7.LitC.litStoredX c.h c.w).ends c.x t a s

theorem litStoredC_of_X {d : Nat} {e : Int64}
    (h : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets d e) : litStoredC.Meets d e :=
  fun c => h c.h c.w c.x

set_option maxRecDepth 20000 in
/-- **`lit_stored` as a callee on the knot**, at the whole view over the map `M`, for every stack need `nd ≥ 16`. -/
theorem litStoredK_of_litStoredCM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {entry : Int64} (h : litStoredC.Meets 16 entry) {nd : Nat} (hnd : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.litStoredK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  have hbasis := litBasisWk_of_keptOKWM M (L2 := L2)
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hview⟩, hrep, hφn, hφt, hslack, hroom⟩ := hargs
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, -, harea⟩ := hacc
  have hlen : y.x.hs.length = 4096 := hh.bi.1
  have hwf : y.σ.store.WF2 := hso.wf2
  have hnames : ConLecheX86.Prove.F7.LitOk.NamesAt y.σ.store y.x.hs (ConLecheX86.Prove.F7.LitOk.slotsOf 2) :=
    ConLecheX86.Prove.View.namesAt_slotsOf_of_hOKW hh 2
  have hnode : y.σ.store.node? y.a.h = some (.e (.strLit y.a.w)) := ConLecheX86.Link.node?_of_viewE hview
  have hbas : ConLecheX86.Prove.F7.LitOk.LitBasis y.σ.store y.fe y.x.kept.lr y.x.hs :=
    ConLecheX86.Prove.View.litBasis_of_wk hh (hbasis y.fe y.x.img y.x.kept y.σ hkept)
  obtain ⟨R, hR⟩ := keptCellsWM_lit_ex M y.S y.B y.x.kept
  refine ⟨((⟨⟨y.σ.store, y.fe, y.x.img, y.x.env, y.φ, y.x.kept.lr, y.x.hs⟩, y.a.h, y.a.w⟩ :
      LArgs), y.lo),
    litFrameM M L y.S y.x y.lim y.e R, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he.1⟩
  · exact Entails.of_eq (cells_splitM M L y.S y.B t.regs.r14.toBitVec t.regs.r15.toBitVec
      y.x y.lim y.φ y.e _ R _ hR h14 h15 rfl rfl rfl rfl)
  · have hf64 : y.φ < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hφt (by simp only [ConLecheX86.Prove.F7.fuelTop]; omega)
    have hlo16 : y.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat :=
      Nat.le_trans (Nat.add_le_add_left hnd _) hroom
    exact ⟨⟨⟨hso, henv.rep, hf64, hlen, hbas⟩, hnode, hdi, hnames⟩, hlo16⟩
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
      (ConLecheX86.Model.litFlagAt (ConLecheX86.F2.Prove.F7.LitC.flags y.σ.store y.fe y.x.hs) y.a.w)
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right f' ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ?_, ⟨hso, htok, henv, hh, hkept⟩,
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).tGeom_refl _, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      Store.Ext.refl _, hf', ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩)
    · refine Entails.of_eq ?_
      rw [← sepConj_assoc]
      exact (cells_splitM M L y.S y.B t.regs.r14.toBitVec t.regs.r15.toBitVec
        y.x y.lim f' y.e _ R _ hR h14 h15 rfl rfl rfl rfl).symm
    · show ConLecheX86.F2.Prove.F7.litStoredM y.a.w y.fe y.σ = _
      have hw : ∀ k : WkN, ConLecheX86.Prove.F7.LitOk.slotH y.x.hs k.idx = y.fe.wk.get k := fun k => (hh.wk k).2
      unfold ConLecheX86.F2.Prove.F7.litStoredM ConLecheX86.Model.litFlagAt ConLecheX86.F2.Prove.F7.LitC.flags
      split
      · exact ConLecheX86.Prove.F7.LitOk.strLitH_run hw
      · exact ConLecheX86.Prove.F7.LitOk.byteLitH_run hw
    · show ConLecheX86.Prove.F7.resB _ y.σ s
      unfold ConLecheX86.Prove.F7.resB
      rw [hres]
      cases ConLecheX86.Model.litFlagAt (ConLecheX86.F2.Prove.F7.LitC.flags y.σ.store y.fe y.x.hs) y.a.w <;> simp

end ConLecheX86.F2.Compose.Bridge.LitStoredKM
