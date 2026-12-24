import ConLecheX86.F2.Prove.F7.ProjFieldHead
import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.F2.Prove.F7.DsAppApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

/-- The head is a definition at one state: it is the same head and a definition at a later state. -/
theorem def_stable [XHost] (W : KView) {fe : EnvV} {xi xi' : KImg (KView.withEnv W)} {σ σ' : RState} {f h : Handle} {v : NodeE}
    (hr : KRep (KView.withEnv W) fe xi σ) (hr' : KRep (KView.withEnv W) fe xi' σ') (hX : σ.store.Ext σ'.store) (hh : Red.appFnS σ.store f = some h)
    (hv : σ.store.viewE? h = some v) (hd : projFieldDefH fe f σ = .ok (true, σ)) : Red.appFnS σ'.store f = some h ∧ projFieldDefH fe f σ' = .ok (true, σ') := by
  have hh' : Red.appFnS σ'.store f = some h := ConLecheX86.F2.Prove.F7.DefeqStuck.DsAppApp.appFnS_ext hX f hh
  refine ⟨hh', ?_⟩
  by_cases h4 : tagOf (.e v) = 4
  · obtain ⟨c, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
    by_cases h0 : σ.store.declOf c = 0
    · rw [ProjFieldHead.def_w0 hh hv h0] at hd; cases hd
    · by_cases hf : ∃ cv a b, fe.findV σ.store c = some (.defnInfo cv a b)
      · obtain ⟨cv, a, b, hf⟩ := hf
        have he : ConLecheX86.F2.Prove.Env.EnvRep σ.store fe xi.img xi.env := hr.2.2.1.1
        have he' : ConLecheX86.F2.Prove.Env.EnvRep σ'.store fe xi'.img xi'.env := hr'.2.2.1.1
        exact ProjFieldHead.def_yes hh' (hX.viewE? hv) (by rw [ConLecheX86.F2.Prove.Env.declOf_stable he he' c]; exact h0)
          (by rw [ConLecheX86.F2.Prove.Env.findV_stable he he' c]; exact hf)
      · rw [ProjFieldHead.def_nodef hh hv h0 (fun cv a b h => hf ⟨cv, a, b, h⟩)] at hd; cases hd
  · rw [ProjFieldHead.def_other hh hv h4] at hd; cases hd

end ConLecheX86.F2.Prove.F7.ProjField16
