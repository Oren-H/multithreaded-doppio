import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F9.PinsC.QRepStep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F9.PinsC

/-- `PinsC.intern_extQ` at `intern2`. -/
theorem intern_extQ {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : Store.Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode2_ext hwf v

theorem storeStepR_intern_of {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hx : Store.Ext st st') (hi : st.intern2 v = some (h, st'))
    (hk : ∀ env, Store.ResOK env st → ConLecheX86.Link.Kept.DeclRes st env → st.resOf v = true → st.KidsOK v) :
    ConLecheX86.Prove.View.StoreStepR st st' := by
  intro E wk env hv hr₀ hd₀ hl₀
  have hr : Store.ResOK env st := ConLecheX86.Prove.View.resOK_withCtx (st := st.withCtx []) (wf_withCtx hwf []) hr₀ st.ctx
  have hd : ConLecheX86.Link.Kept.DeclRes st env := ConLecheX86.Prove.View.declRes_withCtx (st := st.withCtx []) hd₀ st.ctx
  have hl : ConLecheX86.Link.Kept.LitRes st env := ConLecheX86.Prove.View.litRes_withCtx (st := st.withCtx []) hl₀ st.ctx
  have hdecl : st'.decl = st.decl := by
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> rfl
  refine ⟨ConLecheX86.Prove.F9.PinsC.EnvOKV.grow' (ConLecheX86.Prove.F9.PinsC.hdn_of_declResQ hd₀) (wf_withCtx hwf []) hv (wf_withCtx hwf' [])
    (hx.withCtx []) hdecl, ConLecheX86.Prove.View.resOK_withCtx hwf' ?_ []⟩
  rcases intern2_res hwf hi with rfl | ⟨rfl, hbits⟩
  · exact hr
  · intro g hg
    rw [hbits g] at hg
    by_cases hgt : g = placeU st.top v
    · subst hgt
      simp only [↓reduceIte] at hg
      have hkk := hk env hr hd hg
      exact ConLecheX86.Link.Kept.resOf_sound hwf' hx hr hd hl hkk (intern2_spec hwf hkk hi).2.2.1 hg
    · simp only [hgt, ↓reduceIte] at hg
      obtain ⟨e, hde, hre⟩ := hr g hg
      exact ⟨e, decodeE_ext hx hde, hre⟩

end ConLecheX86.F2.Prove.F9.PinsC
