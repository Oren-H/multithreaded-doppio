import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.Models.Head.UnfoldLink
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.F7.InstLr

theorem namesDec_of_decNs {st : Store} : ∀ {hs : List Handle} {Ns : List Name}, st.decNs hs = some Ns → NamesDec st hs Ns
  | [], Ns, h => by
    simp only [Store.decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | k :: ks, Ns, h => by
    simp only [Store.decNs, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨K, hK, Ks, hKs, rfl⟩ := h
    exact .cons hK (namesDec_of_decNs hKs)

theorem extract_all {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) :
    (As.extract 0 args.size).toList.reverse = As.toList.reverse := by
  have h : As.size = args.size := by first | exact ha.1 | exact ha.1.symm
  rw [← h, Array.extract_size]

/-- The levels of a list node decode as the node does. -/
theorem levels_of {st : Store} {us : Handle} {usL : List Handle} {ls : List Level} (hv : st.viewLs? us = some usL) (hd : st.decodeLs us = some ls) :
    st.decodeLList usL = some ls := by
  obtain ⟨hs, h1, h2⟩ := decodeLs_view hd
  rw [hv] at h1
  obtain rfl := Option.some.inj h1
  exact h2

/-- **The walk as `wm_force` and `wm_inst` ask for it.** -/
theorem lrOK_lrH (fe : EnvV) : LrOK (LvS fe) (lrH fe) := by
  intro L t args σ σ' r T T' As h hwf hd _ hL ha
  obtain ⟨n, us, usL, c, st', h1, h2, h3, hnm, h4, h5⟩ := lrH_inv h
  subst h5
  rcases hL with ⟨rfl, -⟩ | ⟨-, n', us', cv, x, hint, ks, ls, g1, g2, g3, g4, -, rfl⟩
  · have := (ConLecheX86.Prove.Store.handle_bounds hwf (node?_of_viewE h1)).1
    exact absurd this (by decide)
  · rw [h1] at g1
    simp only [Option.some.injEq, NodeE.const.injEq] at g1
    obtain ⟨rfl, rfl⟩ := g1
    unfold named at hnm
    rw [hnm] at g2
    obtain rfl := Option.some.inj g2
    have R := ConLecheX86.F2.Prove.Walk.Lr.topF_says hwf ha (namesDec_of_decNs g3) (levels_of h2 g4) hd h4
    refine ⟨R.wf, R.grows.ext, ?_⟩
    rw [← extract_all ha]
    exact R.dec

/-- **The walk as the unfolding asks for it**, where a constant with a link is the one the view finds. -/
theorem lrRuns_lrH {P env : Env} {fe : EnvV}
    (hlink : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) :
    LrRuns P env fe (lrH fe) := by
  intro s₀ t L args T T' As hs hd h0 hL _ ha
  intro r σ' h
  obtain ⟨n, us, usL, c, st', h1, h2, h3, -, h4, h5⟩ := lrH_inv h
  subst h5
  rcases hL with ⟨rfl, -⟩ | ⟨-, K, US, cv, v, hint, g1, g2, g3, rfl⟩
  · exact absurd rfl h0
  · obtain ⟨nh, ush, hv, -, -, hn, hu⟩ := decodeE_const_inv g1
    rw [h1] at hv
    simp only [Option.some.injEq, NodeE.const.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have h6 := ConLecheX86.Link.M3c.rd_findV hs.view hn
    rw [hlink hs h3] at h6
    obtain ⟨ci, k1, k2⟩ := h6
    rw [g2] at k2
    obtain rfl := Option.some.inj k2
    have hks : s₀.store.decNs c.cv.lps = some cv.levelParams := by
      have hcv : ∀ {w : CValH} {cv' : ConstantVal}, s₀.store.decCV w = some cv' → s₀.store.decNs w.lps = some cv'.levelParams := by
        intro w cv' hw
        simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hw
        obtain ⟨_, _, ks, hks, _, _, rfl⟩ := hw
        exact hks
      cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false,
        exists_false, ConstantInfo.defnInfo.injEq] at k1
      obtain ⟨cv', hcv', _, _, rfl, _, _⟩ := k1
      exact hcv hcv'
    have R := ConLecheX86.F2.Prove.Walk.Lr.topF_says hs.wf ha (namesDec_of_decNs hks) (levels_of h2 hu) hd h4
    refine ⟨hs.grow R.wf R.grows, R.grows.ext, ?_⟩
    rw [← extract_all ha]
    exact R.dec

end ConLecheX86.F2.Prove.F7.InstLr
