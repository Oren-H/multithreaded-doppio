import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Models.Head.LinkWalk
import ConLecheX86.F2.Models.Head.LinkWords

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7.InstLr

namespace ConLecheX86.F2.Prove.Head

variable {P env : Env} {fe : EnvV}

/-- **The walk that puts levels and values in at once**, where a constant with a link is the one the view finds. -/
theorem lrAt_lrH (hlink : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) :
    LrAt P env fe (lrH fe) := by
  intro L t args σ σ' r T T' As hk hr ht _ hL ha
  obtain ⟨n, us, usL, c, st', h1, h2, h3, -, h4, rfl⟩ := lrH_inv hr
  rcases hL with ⟨rfl, -⟩ | ⟨-, K, US, cv, v, hint, g1, g2, g3, rfl⟩
  · exact absurd (ConLecheX86.Prove.Store.handle_bounds hk.wf (node?_of_viewE h1)).1 (by decide)
  · obtain ⟨nh, ush, hv, -, -, hn, hu⟩ := decodeE_const_inv g1
    rw [h1] at hv
    simp only [Option.some.injEq, NodeE.const.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have h6 := ConLecheX86.Link.M3c.rd_findV hk.view hn
    rw [hlink hk h3] at h6
    obtain ⟨ci, k1, k2⟩ := h6
    rw [g2] at k2
    obtain rfl := Option.some.inj k2
    have hks : σ.store.decNs c.cv.lps = some cv.levelParams := by
      have hcv : ∀ {w : CValH} {cv' : ConstantVal}, σ.store.decCV w = some cv' → σ.store.decNs w.lps = some cv'.levelParams := by
        intro w cv' hw
        simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hw
        obtain ⟨_, _, ks, hks, _, _, rfl⟩ := hw
        exact hks
      cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false,
        exists_false, ConstantInfo.defnInfo.injEq] at k1
      obtain ⟨cv', hcv', _, _, rfl, _, _⟩ := k1
      exact hcv hcv'
    have R := ConLecheX86.F2.Prove.Walk.Lr.topF_says hk.wf ha (namesDec_of_decNs hks) (levels_of h2 hu) ht h4
    refine ⟨⟨st', _, rfl, R.grows⟩, R.wf, ?_⟩
    rw [← extract_all ha]
    exact R.dec

theorem enterM_ok {σ : RState} (hk : KOKL P env fe σ) : Runs P env fe σ enterM (fun _ _ => True) := by
  intro r s' hr
  by_cases h : 24880 ≤ σ.hm.room
  · rw [enterM_yes h] at hr
    cases hr
    exact ⟨KOKL.hm hk _ rfl, Store.Ext.refl _, trivial⟩
  · rw [enterM_no h] at hr
    cases hr
    exact ⟨hk, Store.Ext.refl _, trivial⟩

theorem leaveM_ok {σ : RState} (hk : KOKL P env fe σ) : Runs P env fe σ leaveM (fun _ _ => True) := by
  intro r s' hr
  rw [leaveM_run] at hr
  cases hr
  exact ⟨KOKL.hm hk _ rfl, Store.Ext.refl _, trivial⟩

theorem askSeenByH_ok {σ : RState} (hk : KOKL P env fe σ) (h : Handle) (i : Nat) : Runs P env fe σ (ConLecheX86.Hand.Model.SeenBy.askSeenByH h i) (fun _ _ => True) := by
  unfold ConLecheX86.Hand.Model.SeenBy.askSeenByH
  refine Runs.bind (xSeenByH_ok hk h i) (fun a s₁ _ hs₁ _ _ => ?_)
  split
  · exact Runs.asks (Runs.pure' hs₁.asked trivial)
  · exact Runs.pure' hs₁ trivial

end ConLecheX86.F2.Prove.Head
