import ConLecheX86.F2.Prove.F7.CtxM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Link2

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.OpenRun

namespace ConLecheX86.F2.Prove.F7

/-- The opening over the store's second form. -/
noncomputable def opF2 : Nat → Handle → Bool → RM Handle := fun d T f => openHF2 d T f

/-- The closing over the store's second form, no binder passed. -/
noncomputable def clF2 : Nat → List Handle → Handle → RM Handle := fun d vs e => closeHF2 d vs e 0

theorem makesVar_mkEF2 : MakesVar Store.WF2 mkEF2 := @fun i T v s s' hw hT h => by
  obtain ⟨st, h1, rfl⟩ := ConLecheX86.Link.liftW_ok.mp h
  have hk : s.store.KidsOK (.e (.fvar i T)) := by
    simp only [Store.KidsOK]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hT
    exact ConLecheX86.Link.decodeE_isSome_of_view hw.toWF hn
  obtain ⟨hw', hx, hn, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hw hk h1
  have hv := ConLecheX86.Link.viewE_of_node hn
  exact ⟨st, hx, hw', hv, Nat.ne_of_gt (ConLecheX86.Link.viewE_pos hw'.toWF hv), rfl⟩

theorem openOK_opF2 : OpenOK Store.WF2 opF2 := OpenOK.of_mk makesVar_mkEF2

/-- **A run under an opened binder.** -/
theorem withOpenF2_eq {α : Type} {d : Nat} {T v : Handle} {f : Bool} {body : Handle → RM α} {s s₁ : RState} (hs : s.strict = false) (hw : s.store.WF2)
    (hT : (s.store.viewE? T).isSome) (h : openC opF2 d T f s = .ok (v, s₁)) :
    withOpenF2 d T body f s = under s.store.ctx (body v) (putCtx s₁ (ctxAt d v s.store.ctx)) := withOpenG_eq openOK_opF2 hs hw hT h

end ConLecheX86.F2.Prove.F7
