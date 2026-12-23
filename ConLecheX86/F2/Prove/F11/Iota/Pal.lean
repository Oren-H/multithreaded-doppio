import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.Pal

/-- A name node of a well-formed store decodes. -/
theorem name_decodes {st : Store} (hwf : st.WF) {h : Handle} (hn : ConLecheX86.Prove.F7.IsNameN st h) :
    (st.decodeN h).isSome := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  exact hd

theorem palive_of_envOKW {fe : EnvV} {st : Store} {img : StoreImg2} {e : EnvImg}
    {cij c : CInfoH} {cs : List CInfoH} {rl : RecRuleH}
    (hwf : st.WF) (hok : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e)
    (hfound : ∀ c ∈ cs, ∃ n, fe.findV st n = some c)
    (hfnd : fe.findV st rl.ctor = some cij)
    (hc : c ∈ cs) (hrl : rl ∈ ConLecheX86.Prove.F11.Iota.recRules c) :
    ConLecheX86.Prove.F11.Iota.PALive st cij rl := by
  refine ⟨?_, ?_, ?_⟩
  · exact ConLecheX86.Prove.F7.liveE_of_decodeE (hok.types _ _ hfnd)
  · intro n hn
    exact name_decodes hwf ((hok.lives _ _ hfnd).2.1 n hn)
  · obtain ⟨n, hn⟩ := hfound c hc
    have hcl := hok.lives _ _ hn
    cases c <;> simp only [ConLecheX86.Prove.F11.Iota.recRules, List.not_mem_nil] at hrl
    exact hcl.2.2 rl hrl

theorem palive_of_krep [X86WP.XHost] {W : ConLecheX86.F2.Prove.F7.KView} {fe : EnvV}
    {im : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState}
    {cij c : CInfoH} {cs : List CInfoH} {rl : RecRuleH}
    (hk : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe im σ)
    (hfound : ∀ c ∈ cs, ∃ n, fe.findV σ.store n = some c)
    (hfnd : fe.findV σ.store rl.ctor = some cij)
    (hc : c ∈ cs) (hrl : rl ∈ ConLecheX86.Prove.F11.Iota.recRules c) :
    ConLecheX86.Prove.F11.Iota.PALive σ.store cij rl :=
  palive_of_envOKW hk.1.wf hk.2.2.1 hfound hfnd hc hrl

end ConLecheX86.F2.Prove.F11.Iota.Pal
