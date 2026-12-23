import ConLecheX86.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.Compose.Outer
import ConLecheX86.Compose.OuterPins
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Compose.OuterFront
import ConLecheX86.Compose.OuterF11M
import ConLecheX86.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.Prove.PinsC16.Compose.Outer

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F9.IfaceWhole (St)
open ConLecheX86.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## The fields of the declaration state outside the store -/

theorem retopSt_pst (A : Nat) (σ : St) : (retopSt A σ).pst = σ.pst := by simp only [retopSt]
theorem retopSt_pins (A : Nat) (σ : St) : (retopSt A σ).pins = σ.pins := by simp only [retopSt]
theorem retopSt_inl (A : Nat) (σ : St) : (retopSt A σ).inl = σ.inl := by simp only [retopSt]

/-! ## The pins' decode facts at the retopped store -/

section
variable {st : Store}

theorem decSet_retop (hwf : st.WF) (t c : Nat) (p : ConLecheX86.Model.Pins.PinSetH) :
    ConLecheX86.Model.Pins.decSet (st.restrict (fun h => decide (h < st.top)) t c) p =
      ConLecheX86.Model.Pins.decSet st p := by
  have hS : (st.restrict (fun h => decide (h < st.top)) t c).decodeS = st.decodeS :=
    funext fun _ => ConLecheX86.Link.decodeS_congr (K := fun _ => true)
      (fun g _ => ConLecheX86.Link.retop_node? hwf t c g) rfl
  have hE : (st.restrict (fun h => decide (h < st.top)) t c).decodeE = st.decodeE :=
    funext (ConLecheX86.Link.retop_decodeE hwf t c)
  have hN : (st.restrict (fun h => decide (h < st.top)) t c).decodeN = st.decodeN :=
    funext (ConLecheX86.Link.retop_decodeN hwf t c)
  simp only [ConLecheX86.Model.Pins.decSet, hS, hE, hN]

theorem pinInv_retop (hwf : st.WF) (t c : Nat) {ps : ConLecheX86.Model.Pins.PinSt}
    (h : ConLecheX86.Link.PinInv st ps) :
    ConLecheX86.Link.PinInv (st.restrict (fun h => decide (h < st.top)) t c) ps := by
  obtain ⟨hs, hle, hd⟩ := h
  exact ⟨hs, hle, fun i hi => by rw [decSet_retop hwf t c]; exact hd i hi⟩

theorem inlineOK_retop (hwf : st.WF) (t c : Nat) {a l : Handle} (h : ConLecheX86.Link.InlineOK st a l) :
    ConLecheX86.Link.InlineOK (st.restrict (fun h => decide (h < st.top)) t c) a l :=
  ⟨by rw [ConLecheX86.Link.retop_decodeN hwf]; exact h.anon,
   by rw [ConLecheX86.Link.retop_decodeL hwf]; exact h.lzero⟩

end

/-! ## The three parts -/

section
variable [XHost]

open ConLecheX86.Compose.OuterPins.C16 in
theorem pinsAccP_retopC16 (A : Nat) (σ : St) (o : PinsG) : PinsAccP (retopSt A σ) o = PinsAccP σ o := by
  unfold PinsAccP
  rw [retopSt_pst]

open ConLecheX86.Compose.OuterPins.C16 in
theorem pinsPure_retopC16 (A : Nat) {σ : St} {o : PinsG} (hwf : σ.core.store.WF) (h : PinsPure σ o) :
    PinsPure (retopSt A σ) o := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold PinsPure
  rw [retopSt_pst, retopSt_pins, retopSt_inl, retopSt_store, pinsAccP_retopC16]
  exact ⟨h1, h2, h3, h4, pinInv_retop hwf _ _ h5, h6, inlineOK_retop hwf _ _ h7, h8⟩

open ConLecheX86.Compose.OuterPins.C16 in
theorem pinsMem_retopC16 (A : Nat) (S : BitVec 64) (σ : St) (o : PinsG) :
    PinsMem S (retopSt A σ) o = PinsMem S σ o := by
  unfold PinsMem
  rw [retopSt_pst]

open ConLecheX86.Compose.OuterPins.C16 in
/-- **The capped pins' part is kept by the retop** on a well formed store (`theOuterCM`'s pins' part). -/
theorem pinsCells_retopC16 (A : Nat) (S B : BitVec 64) {σ : St} (o : PinsG) (hwf : σ.core.store.WF) :
    ConLecheX86.Compose.OuterPins.C16.cells S B σ o ⊢
      ConLecheX86.Compose.OuterPins.C16.cells S B (retopSt A σ) o := by
  unfold ConLecheX86.Compose.OuterPins.C16.cells
  rw [pinsMem_retopC16]
  exact pure_elim (fun hP => Entails.pure_right (pinsPure_retopC16 A hwf hP) (entails_refl _))

/-- The front's part does not read the state (stated at two free states). -/
theorem frontCells_any (S B : BitVec 64) (σ σ' : St) (P : SepProp) :
    ConLecheX86.Compose.OuterFront.cells S B σ P = ConLecheX86.Compose.OuterFront.cells S B σ' P := rfl

end

end ConLecheX86.Prove.F9.ClCheckCap
