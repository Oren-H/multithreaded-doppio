import ConLecheX86.Prove.Env.Base

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

/-- A name node's word lies below the store's top. -/
theorem name_word_lt_top {st : Store} {h : Handle} {v : NodeN} (hwf : st.WF)
    (hn : st.node? h = some (.n v)) : h + 2 < st.top := by
  unfold Store.node? at hn
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; simp at hn
  | some ent =>
    rw [hent] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    have hsp := (hwf.span h ent hent).2
    have hw : 3 ≤ ent.node.words := by
      rw [hn]; cases v <;> simp [Node.words]
    calc h + 2 < h + 3 := Nat.lt_succ_self _
      _ ≤ h + ent.node.words := Nat.add_le_add_left hw h
      _ ≤ st.top := hsp

/-- An old name node keeps its name word across a `Grow`. -/
theorem nw_grow {st : Store} {img img' : StoreImg} {h : Handle} {v : NodeN} (hok : StoreImgOK st img)
    (hg : Grow img img') (hn : st.node? h = some (.n v)) : nw img'.ws h = nw img.ws h := by
  unfold nw
  have hlt := name_word_lt_top hok.wf hn
  have htop := hok.top
  rw [hg.old (h + 2) (by rw [htop]; exact hlt)]

/-- A node of `st` is a node of a larger store. -/
theorem node_ext {st st' : Store} {h : Handle} {v : Node} (hx : st.Ext st') (hn : st.node? h = some v) :
    st'.node? h = some v := by
  unfold Store.node? at hn ⊢
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; simp at hn
  | some ent => rw [hent] at hn; rw [hx.nodes h ent hent]; exact hn

theorem declOf_eq {st st' : Store} (hd : st'.decl = st.decl) (h : Handle) : st'.declOf h = st.declOf h := by
  unfold Store.declOf; rw [hd]

/-- **A store step keeps the environment's view** (same `V`, same environment image). -/
theorem EnvRep.of_step {st st' : Store} {V : EnvV} {img img' : StoreImg} {e : EnvImg}
    (hok : StoreImgOK st img) (hr : EnvRep st V img e) (hx : st.Ext st') (hd : st'.decl = st.decl)
    (hg : Grow img img')
    (hnew : ∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → st.node? h = none → nw img'.ws h = 0) :
    EnvRep st' V img' e := by
  have hdecl := declOf_eq hd
  have hold : ∀ h, st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v) := hr.decl_name
  refine
    { et_pos := hr.et_pos, et_le := hr.et_le, ews_cap := hr.ews_cap, rt_le := hr.rt_le, eb_geom := hr.eb_geom,
      rb_geom := hr.rb_geom, ob_geom := hr.ob_geom,
      ows_len := hr.ows_len, mws_len := hr.mws_len, rws_len := hr.rws_len, off_len := hr.off_len,
      off_pos := hr.off_pos, off_mono := hr.off_mono, crec := hr.crec, word := ?_, decl_name := ?_,
      own_decl := ?_, name := ?_, tile := hr.tile, own := ?_, tables := hr.tables, tables_in := hr.tables_in,
      n_le := hr.n_le, ovl_len := hr.ovl_len, ovl := hr.ovl, map := hr.map, probe := hr.probe, fresh := ?_,
      laid := hr.laid, w0 := hr.w0, thm0 := hr.thm0 }
  · intro h v hn
    cases hs : st.node? h with
    | none =>
      have h0 : nw img'.ws h = 0 := hnew h v hn hs
      have hd0 : st.declOf h = 0 := by
        cases hz : st.declOf h with
        | zero => rfl
        | succ m =>
          obtain ⟨w, hw⟩ := hold h (by omega)
          rw [hs] at hw; cases hw
      rw [hdecl, hd0, h0]
      exact ⟨Iff.rfl, fun k hk => absurd hk (by omega)⟩
    | some w =>
      have hw' := node_ext hx hs
      rw [hn] at hw'
      have hwv : w = .n v := (Option.some.inj hw').symm
      subst hwv
      rw [hdecl, nw_grow hok hg hs]
      exact hr.word h v hs
  · intro h hne
    rw [hdecl] at hne
    obtain ⟨v, hv⟩ := hold h hne
    exact ⟨v, node_ext hx hv⟩
  · intro k c hc
    rw [hdecl]; exact hr.own_decl k c hc
  · intro h v k c hn hk hc
    rw [hdecl] at hk
    obtain ⟨w, hw⟩ := hold h (by omega)
    exact hr.name h w k c hw hk hc
  · intro k c o hc ho
    have hk := hr.own_decl k c hc
    obtain ⟨w, hw⟩ := hold c.cv.name (by omega)
    rw [nw_grow hok hg hw]
    exact hr.own k c o hc ho
  · intro j hj
    obtain ⟨h1, h2, v, hv⟩ := hr.fresh j hj
    exact ⟨h1, by rw [nw_grow hok hg hv]; exact h2, v, node_ext hx hv⟩

end ConLecheX86.Prove.Env
