import ConLecheX86.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.Compose.Outer
import ConLecheX86.Compose.OuterPins
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Compose.OuterFront
import ConLecheX86.Prove.F0.LayoutMap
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
   by rw [ConLecheX86.Link.retop_decodeL hwf]; exact h.lzero, h.ctx⟩

end

/-! ## The three parts -/

section
variable [XHost]

end

end ConLecheX86.Prove.F9.ClCheckCap
