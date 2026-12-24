import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA

/-- What `internE2` does to the store: nothing, or one expression node added at `placeU st.top`. -/
theorem internE_cases {st st' : Store} {nd : NodeE} {h : Handle} (hmk : st.internE2 nd = some (h, st')) :
    st' = st ∨ (h = placeU st.top (.e nd) ∧ st' = addNode2 st (.e nd)) := by
  rcases intern2_cases hmk with ⟨-, rfl⟩ | ⟨-, -, -, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, h2⟩

theorem internE_ext {st st' : Store} (hwf : st.WF) {nd : NodeE} {h : Handle}
    (hmk : st.internE2 nd = some (h, st')) : Store.Ext st st' := by
  rcases internE_cases hmk with rfl | ⟨-, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode2_ext hwf _

theorem internE_decl {st st' : Store} {nd : NodeE} {h : Handle} (hmk : st.internE2 nd = some (h, st')) :
    st'.decl = st.decl := by
  rcases internE_cases hmk with rfl | ⟨-, rfl⟩ <;> rfl

private theorem addNode2_new {st : Store} {v : Node} {g : Handle} {ent : Entry}
    (h1 : (addNode2 st v).nodes[g]? = some ent) (h2 : st.nodes[g]? = none) :
    g = placeU st.top v ∧ ent.node = v := by
  rw [addNode2_nodes] at h1
  split at h1
  · rename_i hg
    cases h1
    exact ⟨hg.symm, rfl⟩
  · rw [h1] at h2; cases h2

theorem internE_new {st st' : Store} {nd : NodeE} {h : Handle} (hmk : st.internE2 nd = some (h, st'))
    {g : Handle} {ent : Entry} (h1 : st'.nodes[g]? = some ent) (h2 : st.nodes[g]? = none) :
    g = h ∧ ent.node = .e nd := by
  rcases internE_cases hmk with rfl | ⟨rfl, rfl⟩
  · rw [h1] at h2; cases h2
  · exact addNode2_new h1 h2

/-! ## `qStep_all` -/

theorem qStep_all [X86WP.XHost] (T : ConLecheX86.Prove.Store.Tables2) : QStep T := by
  intro x nd st' img' tv' h hnc hq hmk hok htab hg hf hpad
  have hext := internE_ext hq.img.wf hmk
  have hdecl := internE_decl hmk
  have hR := ConLecheX86.F2.Prove.F9.PinsC.storeStepR_internE hq.img.wf hok.wf hmk hnc
  refine ⟨?_, hext, hg, ?_, hdecl, hR.1, hR.2.1, hR.2.2, hpad⟩
  · exact
      { img := hok
        tab := htab
        env := by
          refine ConLecheX86.F2.Prove.Env.EnvRep.of_step hq.img hq.env hext hdecl hg ?_
          intro g v hn ho
          exfalso
          obtain ⟨ent, hent, he⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
          have ho' : x.st.nodes[g]? = none := by
            unfold Store.node? at ho
            cases hc : x.st.nodes[g]? with
            | none => rfl
            | some e => rw [hc] at ho; cases ho
          have := (internE_new hmk hent ho').2
          rw [he] at this; cases this
        okv := ConLecheX86.Prove.F9.PinsC.EnvOKV.grow' hq.env.decl_name hq.img.wf hq.okv hok.wf hext hdecl
        pins := ConLecheX86.Prove.F9.Pin.PinsOK.ext hext hq.pins
        fuel := hq.fuel
        slack := hq.slack
        wlen := hq.wlen
        wfit := hq.wfit
        stamps := hq.stamps
        lit := litBasis_of_decl hdecl hq.lit
        closed := hext.ctx.trans hq.closed
        res := hq.res.step hext hdecl hR.1 hR.2.1 hR.2.2 }
  · intro g ent h1 h2 w hw
    obtain ⟨rfl, he⟩ := internE_new hmk h1 h2
    rw [he] at hw
    apply hf w hw
    rcases internE_cases hmk with rfl | ⟨rfl, -⟩
    · rw [h1] at h2; cases h2
    · rw [hq.img.top]; exact top_le_place _ _

end ConLecheX86.F2.Prove.F9.PinsC.SCA
