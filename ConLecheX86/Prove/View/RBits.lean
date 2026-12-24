import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F9.PinsC.QRepStep
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.M2.MarkS
import ConLecheX86.M3k.Install
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.M4a.WalksLink

open Kraken.X64

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.View

/-- At an empty overlay the view is its base view (structure eta). -/
theorem ofT_eq_of_ovl {V : EnvV} (h : V.ovl = []) : EnvV.ofT V.base V.wk = V := by
  obtain ⟨b, o, w⟩ := V
  simp only at h
  subst h
  rfl

/-- **The kept put's refresh** (M4a's `resMarkH` with the store's literal flags at a boundary view `V` over the same
table and well-known names): it keeps `RBase` (M2's `resMarkH_sound`: only the R set changes, soundly). -/
theorem RBase.resMarkH {st st' : Store} {fe V : EnvV} {x : Handle} {e : Expr} {b : Bool} (hwf : st.WF)
    (h : RBase st fe) (hb : V.base = fe.base) (hw : V.wk = fe.wk) (hV : V.ovl = [])
    (hd : st.decodeE x = some e) (hrun : resMarkH st V st.natRes st.strRes x = some (b, st')) :
    RBase st' fe := by
  obtain ⟨env, hv, hr, hD, hL⟩ := h
  have hv0 : EnvOKV (st.withCtx []) V env := by
    rw [← ofT_eq_of_ovl hV, hb, hw]
    exact hv
  obtain ⟨e₀, hd₀⟩ := decodeE_someCtx [] hwf hd
  have hrun₀ : ConLecheX86.Model.resMarkH (st.withCtx []) V st.natRes st.strRes x = some (b, st'.withCtx []) := by
    rw [resMarkH_withCtx, hrun]; rfl
  obtain ⟨heq, hr', -, hv', hx⟩ := resMarkH_sound (wf_withCtx hwf []) hv0 (fun _ => hr) hL.nat hL.str hd₀ hrun₀
  have hdecl : (st'.withCtx []).decl = (st.withCtx []).decl := by rw [heq]
  have hn : (st'.withCtx []).natRes = (st.withCtx []).natRes := by rw [heq]
  have hs : (st'.withCtx []).strRes = (st.withCtx []).strRes := by rw [heq]
  refine ⟨env, ?_, hr' hV, hD.ext hx hdecl, hL.ext hn hs⟩
  rw [← hb, ← hw, ofT_eq_of_ovl hV]
  exact hv'

/-- **`kr_fresh`'s store**: at a boundary view the refresh above, inside a block
phase the store itself. -/
theorem RBase.freshStore {st st' : Store} {fe V : EnvV} {x : Handle} {e : Expr} (hwf : st.WF)
    (h : RBase st fe) (hb : V.base = fe.base) (hw : V.wk = fe.wk) (hd : st.decodeE x = some e)
    (hf : ConLecheX86.Prove.Kept.Fresh.freshStore st V x = some st') : RBase st' fe := by
  unfold ConLecheX86.Prove.Kept.Fresh.freshStore at hf
  split at hf
  · rename_i hV
    obtain ⟨⟨b, r⟩, hr, heq⟩ := Option.map_eq_some_iff.mp hf
    cases heq
    exact RBase.resMarkH hwf h hb hw (List.isEmpty_iff.mp hV) hd hr
  · cases hf
    exact h

theorem RBase.freshFor {s s' : RState} {fe V : EnvV} {k : Handle} (hwf : s.store.WF) (h : RBase s.store fe)
    (hb : V.base = fe.base) (hw : V.wk = fe.wk) (hd : (s.store.decodeE k).isSome)
    (hfr : s.freshFor V k = some s') : RBase s'.store fe := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  by_cases hbit : s.store.resBit k = true
  · rw [ConLecheX86.Prove.Kept.freshFor_set hbit] at hfr
    cases hfr
    exact h
  · have hc : s.freshFor V k = s.fresh V k := by
      simp [RState.freshFor, hbit]
    rw [hc, ConLecheX86.Prove.Kept.fresh_eq] at hfr
    cases hs : ConLecheX86.Prove.Kept.Fresh.freshStore s.store V k with
    | none => rw [hs] at hfr; cases hfr
    | some st' =>
      rw [hs] at hfr
      cases hfr
      exact RBase.freshStore hwf h hb hw he hs

/-- The refresh at a put site keeps the store well formed (only its R set changes). -/
theorem wf_freshFor {s s' : RState} {V : EnvV} {k : Handle} (hwf : s.store.WF)
    (hfr : s.freshFor V k = some s') : s'.store.WF := by
  by_cases hbit : s.store.resBit k = true
  · rw [ConLecheX86.Prove.Kept.freshFor_set hbit] at hfr
    cases hfr
    exact hwf
  · have hc : s.freshFor V k = s.fresh V k := by
      simp [RState.freshFor, hbit]
    rw [hc, ConLecheX86.Prove.Kept.fresh_eq] at hfr
    obtain ⟨st1, hst, rfl⟩ := Option.map_eq_some_iff.1 hfr
    have e := ConLecheX86.Prove.Kept.Fresh.freshStore_res hst
    show st1.WF
    rw [e]
    exact ConLecheX86.Link.WF_res _ _ hwf

/-- **An install, and the initial state**: `RBase` at a table whose `EnvOK` holds, from the R bits' soundness at its environment. -/
theorem RBase.of_envOK {st : Store} {fe : EnvV} {env : Env} (hc : st.ctx = []) (hok : EnvOK st fe.base env) (hwk : WkOK st fe.wk)
    (hR : Store.ResOK env st) : RBase st fe :=
  .of_closed hc ⟨env, Install.envOKV_ofT hok hwk, hR, ConLecheX86.Link.Kept.EnvOK.declRes hok,
    ConLecheX86.Link.Kept.EnvOK.litRes hok⟩

end ConLecheX86.Prove.View
