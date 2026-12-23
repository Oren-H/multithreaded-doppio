import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.G2.Ctors

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P7.RulesOk

open ConLecheX86.Prove.F11

/-! ## The monad -/

section Monad
variable {σ : Type}

theorem am_bind_ok {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s1 : σ} {v : α} (h : m s = .ok (v, s1)) :
    (m >>= f) s = f v s1 := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = _
  rw [h]; rfl

theorem am_bind_inv {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s' : σ} {w : β}
    (h : (m >>= f) s = .ok (w, s')) : ∃ v s1, m s = .ok (v, s1) ∧ f v s1 = .ok (w, s') := by
  have e : (m >>= f) s = (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) := rfl
  rw [e] at h
  cases hm : m s with
  | error x => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem am_pure_inv {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) : a = b ∧ s = s' := by
  have e : (pure a : AM σ α) s = .ok (a, s) := rfl
  rw [e] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

end Monad

/-! ## The model's steps -/

section Model
variable {I : IndCtx RState}

end Model

/-! ## Liveness under the store's growth -/

theorem NfLive.ext {st st' : Store} (hx : st.Ext st') {e : NestCtorNf} (h : Dgen.NfLive st e) :
    Dgen.NfLive st' e :=
  ⟨Leaf.LiveNm.ext hx h.1, P2.isSome_decodeLs_ext hx h.2.1, F7.LiveE.ext hx h.2.2.1,
    fun h' hh => F7.LiveE.ext hx (h.2.2.2 h' hh)⟩

/-- **A class's handles stay live as the store grows.** -/
theorem TmLiveG.ext {st st' : Store} (hx : st.Ext st') {M : TargetMajor} (h : Dgen.TmLiveG st M) :
    Dgen.TmLiveG st' M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨Leaf.LiveNm.ext hx h1, P2.isSome_decodeLs_ext hx h2, fun hm => ?_, fun x hx' => F7.LiveE.ext hx (h4 x hx'),
    fun x hx' => F7.LiveE.ext hx (h5 x hx'), fun c hc => G2.Ctors.CVLiveN.ext hx (h6 c hc),
    fun e he => NfLive.ext hx (h7 e he)⟩
  obtain ⟨⟨v, hv⟩, ⟨vs, hvs⟩⟩ := h3 hm
  exact ⟨⟨v, hx.node? hv⟩, ⟨vs, hx.viewLs? hvs⟩⟩

end ConLecheX86.Prove.F11.G4.P7.RulesOk
