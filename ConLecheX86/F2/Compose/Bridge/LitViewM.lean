import ConLecheX86.F2.Prove.F7.ByteLit.Callees
import ConLecheX86.F2.Prove.View.LitSlotFacts
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.LitViewM

/-- **The slots of the literals' code** at a store whose H area holds the well-known names and the pinned terms. -/
theorem litSlots_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (hwf : st.WF)
    (h : ConLecheX86.Prove.View.HOKW fe st hs) : ConLecheX86.F2.Prove.F7.LitSlots fe st hs where
  len := by have : hs.length = 4096 := h.bi.1; omega
  strN := (h.wk .stringName).2
  byteN := (h.wk .byteArrayName).2
  sizeN := (h.wk .byteArraySizeName).2
  getN := (h.wk .byteArrayGetAsNatName).2
  zero := by
    have hd : st.decodeE (hs.getD 70 0#32).toNat = some (.const natZeroName []) :=
      h.bi.2 70 _ ConLecheX86.Prove.View.gH_natZero
    obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
    obtain rfl : nh = fe.wk.get .natZeroName := decodeN_inj hwf hn (h.wkOK .natZeroName)
    exact ⟨ush, node?_of_viewE hv, ConLecheX86.Prove.View.ls_nil_of_decode hus⟩
  string := fun σ hσ => ConLecheX86.F2.Prove.View.stringTy_run hwf h.wkOK h.bi σ hσ
  byteArray := fun σ hσ => ConLecheX86.F2.Prove.View.byteArrayTy_run hwf h.wkOK h.bi σ hσ
  terms := fun σ hσ => ConLecheX86.F2.Prove.View.byteTerms_run hwf h.bi σ hσ
  live82 := (ConLecheX86.F2.Prove.View.litSlots_live h.bi).1
  live103 := (ConLecheX86.F2.Prove.View.litSlots_live h.bi).2.1
  live104 := (ConLecheX86.F2.Prove.View.litSlots_live h.bi).2.2.1
  live105 := (ConLecheX86.F2.Prove.View.litSlots_live h.bi).2.2.2.1
  live106 := (ConLecheX86.F2.Prove.View.litSlots_live h.bi).2.2.2.2.1
  live107 := (ConLecheX86.F2.Prove.View.litSlots_live h.bi).2.2.2.2.2

variable [X86WP.XHost]

/-- **`LitView` at the whole view over the map.** -/
theorem litView_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.LitView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  fun _ _ _ h => litSlots_of_hOKW h.1.wf h.2.2.2.1

/-- **`LitView` at the whole view over the map with its environment.** -/
theorem litView_withEnv_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.LitView
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
  fun _ _ _ h => litSlots_of_hOKW h.1.wf h.2.2.2.1

end ConLecheX86.F2.Compose.Bridge.LitViewM
