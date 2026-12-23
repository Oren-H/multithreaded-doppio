import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Env.Step

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F7

theorem w2_lgrow {st st' : Store} {img img' : StoreImg2} {h : Handle} {v : NodeN} (hok : StoreImgOK2 st img)
    (hwf' : st'.WF2) (hx : st.Ext st') (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img')
    (hn : st.node? h = some (.n v)) :
    u64At img'.us (h + 4) = u64At img.us (h + 4) := by
  have hlt := ConLecheX86.F2.Prove.Env.name_word_lt_top2 hok.wf2 hn
  have htop := hok.top
  have hn' := ConLecheX86.Prove.Env.node_ext hx hn
  have hu : ∀ m, (m = h + 4 ∨ m = h + 5) → img'.us.getD m 0 = img.us.getD m 0 := by
    intro m hm
    rcases hg.old m (by rw [htop]; simp only [Handle] at *; omega) with he | ⟨h', hj, u, hu⟩
    · exact he
    · exfalso
      rcases hm with hm | hm
      · have hh : h' = h := by simp only [Handle] at *; omega
        subst hh
        simp only [Store.viewL?, hn'] at hu
        exact absurd hu (by simp)
      · have hh : h' = h + 1 := by simp only [Handle] at *; omega
        subst hh
        have hl : ∃ e₂ : Entry, st'.nodes[h + 1]? = some e₂ := by
          unfold Store.viewL? Store.node? at hu
          cases he2 : st'.nodes[h + 1]? with
          | none => rw [he2] at hu; simp at hu
          | some e₂ => exact ⟨e₂, rfl⟩
        obtain ⟨e₂, he₂⟩ := hl
        have hn1 : (st'.nodes[h]?).map Entry.node = some (.n v) := hn'
        rw [Option.map_eq_some_iff] at hn1
        obtain ⟨e₁, he₁, hnode⟩ := hn1
        have hap := hwf'.apart h e₁ (h + 1) e₂ he₁ he₂ (by simp only [Handle] at *; omega)
        have hw : 6 ≤ e₁.node.units := by
          rw [hnode]; cases v <;> simp [Node.units, Node.small, Node.words]
        simp only [Handle] at *; omega
  unfold u64At
  rw [hu (h + 4) (Or.inl rfl), hu (h + 4 + 1) (Or.inr (by simp only [Handle] at *))]

theorem nw_lgrow {st st' : Store} {img img' : StoreImg2} {h : Handle} {v : NodeN} (hok : StoreImgOK2 st img)
    (hwf' : st'.WF2) (hx : st.Ext st') (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img')
    (hn : st.node? h = some (.n v)) :
    ConLecheX86.F2.Prove.Env.nw img'.us h = ConLecheX86.F2.Prove.Env.nw img.us h := by
  unfold ConLecheX86.F2.Prove.Env.nw; rw [w2_lgrow hok hwf' hx hg hn]

def LFresh (st st' : Store) (img' : StoreImg2) : Prop :=
  ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
    ∀ w ∈ cacheWords2 ent.node, u64At img'.us (h + 2 * w) = 0#64 ∨
      (w = 2 ∧ ConLecheX86.Prove.Lvl.LvlC.IsL st' h ∧ img'.us.getD (h + 5) 0#32 = 0#32)

/-- A name node a level call makes has its pair `u64At us (h + 4)` = 0 (the lsimp disjunct is a level node's). -/
theorem w2_new_of_lfresh {st st' : Store} {img' : StoreImg2} (hfresh : LFresh st st' img')
    {h : Handle} {v : NodeN} (hn : st'.node? h = some (.n v)) (hn0 : st.node? h = none) :
    u64At img'.us (h + 4) = 0#64 := by
  have hn1 := hn
  have hn' : (st'.nodes[h]?).map Entry.node = some (.n v) := hn
  have hn0' : (st.nodes[h]?).map Entry.node = none := hn0
  rw [Option.map_eq_some_iff] at hn'
  rw [Option.map_eq_none_iff] at hn0'
  obtain ⟨ent, hent, hnode⟩ := hn'
  rcases hfresh h ent hent hn0' 2 (by rw [hnode]; simp [cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords])
    with h0 | ⟨-, ⟨u, hu⟩, -⟩
  · exact h0
  · simp only [Store.viewL?, hn1] at hu
    exact absurd hu (by simp)

/-- A new name node's name word is 0. -/
theorem nw_new_of_lfresh {st st' : Store} {img' : StoreImg2} (hfresh : LFresh st st' img') :
    ∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → st.node? h = none →
      ConLecheX86.F2.Prove.Env.nw img'.us h = 0 := by
  intro h v hn hn0
  have h2 : u64At img'.us (h + 4) = 0 := w2_new_of_lfresh hfresh hn hn0
  show fld (u64At img'.us (h + 4)) 0 32 = 0
  rw [h2]
  rfl

theorem envRep_of_lstep {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hok : StoreImgOK2 st img) (hwf' : st'.WF2) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hx : st.Ext st')
    (hd : st'.decl = st.decl) (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img')
    (hnew : ∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → st.node? h = none →
      ConLecheX86.F2.Prove.Env.nw img'.us h = 0) :
    ConLecheX86.F2.Prove.Env.EnvRep st' V img' e := by
  have hdecl := ConLecheX86.Prove.Env.declOf_eq hd
  have hold : ∀ h, st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v) := hr.decl_name
  refine
    { et_pos := hr.et_pos, et_le := hr.et_le, ews_cap := hr.ews_cap, rt_le := hr.rt_le, eb_geom := hr.eb_geom,
      rb_geom := hr.rb_geom, ob_geom := hr.ob_geom, rb_eb := hr.rb_eb,
      ows_len := hr.ows_len, mws_len := hr.mws_len, rws_len := hr.rws_len, off_len := hr.off_len,
      off_pos := hr.off_pos, off_mono := hr.off_mono, crec := hr.crec, word := ?_, decl_name := ?_,
      own_decl := ?_, name := ?_, tile := hr.tile, own := ?_, tables := hr.tables, tables_in := hr.tables_in,
      n_le := hr.n_le, ovl_len := hr.ovl_len, ovl := hr.ovl, map := hr.map, probe := hr.probe, fresh := ?_,
      laid := hr.laid, w0 := hr.w0, thm0 := hr.thm0 }
  · intro h v hn
    cases hs : st.node? h with
    | none =>
      have h0 : ConLecheX86.F2.Prove.Env.nw img'.us h = 0 := hnew h v hn hs
      have hd0 : st.declOf h = 0 := by
        cases hz : st.declOf h with
        | zero => rfl
        | succ m =>
          obtain ⟨w, hw⟩ := hold h (by omega)
          rw [hs] at hw; cases hw
      rw [hdecl, hd0, h0]
      exact ⟨Iff.rfl, fun k hk => absurd hk (by omega)⟩
    | some w =>
      have hw' := ConLecheX86.Prove.Env.node_ext hx hs
      rw [hn] at hw'
      have hwv : w = .n v := (Option.some.inj hw').symm
      subst hwv
      rw [hdecl, nw_lgrow hok hwf' hx hg hs]
      exact hr.word h v hs
  · intro h hne
    rw [hdecl] at hne
    obtain ⟨v, hv⟩ := hold h hne
    exact ⟨v, ConLecheX86.Prove.Env.node_ext hx hv⟩
  · intro k c hc
    rw [hdecl]; exact hr.own_decl k c hc
  · intro h v k c hn hk hc
    rw [hdecl] at hk
    obtain ⟨w, hw⟩ := hold h (by omega)
    exact hr.name h w k c hw hk hc
  · intro k c o hc ho
    have hk := hr.own_decl k c hc
    obtain ⟨w, hw⟩ := hold c.cv.name (by omega)
    rw [nw_lgrow hok hwf' hx hg hw]
    exact hr.own k c o hc ho
  · intro j hj
    obtain ⟨h1, h2, v, hv⟩ := hr.fresh j hj
    exact ⟨h1, by rw [nw_lgrow hok hwf' hx hg hv]; exact h2, v, ConLecheX86.Prove.Env.node_ext hx hv⟩

theorem NameFlagsOK.of_lstep {st st' : Store} {img img' : StoreImg2} {wk : Wk} (h : NameFlagsOK st wk img.us)
    (hwk : ConLecheX86.Prove.F7.WkNames st wk) (hok : StoreImgOK2 st img) (hwf' : st'.WF2) (hx : st.Ext st')
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img') (hfresh : LFresh st st' img') :
    NameFlagsOK st' wk img'.us :=
  h.of_words hwk hx (fun _ _ hn => w2_lgrow hok hwf' hx hg hn) (fun _ _ hn hn0 => w2_new_of_lfresh hfresh hn hn0)

theorem EnvOKW.of_lstep {fe : EnvV} {st st' : Store} {img img' : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (h : EnvOKW fe st img e) (hok : StoreImgOK2 st img) (hwf' : st'.WF2) (hx : st.Ext st')
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img') (hfresh : LFresh st st' img')
    (hd : st'.decl = st.decl) : EnvOKW fe st' img' e where
  rep := envRep_of_lstep hok hwf' h.rep hx hd hg (nw_new_of_lfresh hfresh)
  names := h.names.of_step hx hd
  types := h.types.of_step hx hd
  tctors := h.tctors.of_step hx hd
  lives := h.lives.of_step hx hd
  tbodies := h.tbodies.of_step hx hd
  decs := h.decs.of_step hx hd
  flags := h.flags.of_lstep h.wkN hok hwf' hx hg hfresh
  wkN := h.wkN.ext hx
  envDec := h.envDec.of_step hx
  decls := ConLecheX86.F2.Prove.Store.DeclWordOK.of_words h.decls hok.wf2 h.rep.decl_name hx hd
    (fun _ _ hn => w2_lgrow hok hwf' hx hg hn) (fun _ _ hn hn0 => w2_new_of_lfresh hfresh hn hn0)
  flagsX := h.flagsX.of_words h.wkN hx (fun _ _ hn => w2_lgrow hok hwf' hx hg hn)
    (fun _ _ hn hn0 => w2_new_of_lfresh hfresh hn hn0)
  ovlDec := h.ovlDec.of_ext hx

end ConLecheX86.F2.Prove.F7
