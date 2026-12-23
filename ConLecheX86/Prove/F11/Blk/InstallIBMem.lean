import ConLecheX86.Prove.F11.Blk.InstallIBCuts
import ConLecheX86.Prove.F11.Blk.InstallIBMeas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-! ## Helpers: one word of a record of the read-only chunks -/

/-- A word of a run of a list, by its index in the list. -/
theorem getD_take_drop' (ws : List (BitVec 64)) (o c j : Nat) (hj : j < c) :
    ((ws.drop o).take c).getD j 0#64 = ws.getD (o + j) 0#64 := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

/-- **Word `j` of a record of the chunks is itself a one-word record of the chunks.** -/
theorem inRO_word {R : RO} {a : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : InRO R a ws)
    (hj : j < ws.length) : InRO R (a + BitVec.ofNat 64 (8 * j)) [ws.getD j 0#64] := by
  obtain ⟨c, hc, o, rfl, hl, hr⟩ := h
  have hjc : o + j < c.2.length := by omega
  refine ⟨c, hc, o + j, ?_, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
  · have e : 8 * o + 8 * j = 8 * (o + j) := by omega
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, e]
  · have e1 : ws.getD j 0#64 = c.2.getD (o + j) 0#64 := by
      have h0 := getD_take_drop' c.2 o ws.length j hj
      rwa [← hr] at h0
    have e3 : c.2.getD (o + j) 0#64 = c.2[o + j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc]
    rw [e1, e3]
    show [c.2[o + j]] = List.take 1 (List.drop (o + j) c.2)
    rw [List.drop_eq_getElem_cons hjc]
    rfl

/-- **Word `j` of a record of the chunks, as a read-only cell beside the chunks** (an equality, so it may be
rewritten in a memory assertion and in a cut's assertion alike). -/
theorem ro_cell {R : RO} {a : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : InRO R a ws)
    (hj : j < ws.length) :
    ROCells R = ROCells R ∗ ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) := by
  have hw := inRO_word h hj
  refine X86WP.Heap.Entails.antisymm ?_ ?_
  · refine SepProp.entails_trans (ro_take hw) ?_
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, SepProp.sepConj_emp]
    exact SepProp.entails_refl _
  · refine SepProp.entails_trans ?_ (ro_give hw)
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, SepProp.sepConj_emp]
    exact SepProp.entails_refl _

theorem inRO_rdok [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R)
    (h : InRO R a rec) : RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hR.1.sub _ _ (by omega)
    · exact ih hR.2 ⟨c', hc', o, rfl, hl, hr⟩

/-- Three separating existentials of a memory assertion, opened. -/
theorem sat_ex3 {α β γ : Type} {A : α → β → γ → SepProp} {mm : Mem 64}
    (h : mm ⊨ (∃∗ x, ∃∗ y, ∃∗ z, A x y z)) : ∃ x y z, mm ⊨ A x y z := by
  obtain ⟨hp, ⟨x, y, z, hA⟩, hkm⟩ := h
  exact ⟨x, y, z, hp, hA, hkm⟩

/-! ## The region -/

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

end ConLecheX86.Prove.F11.Blk.IIns
