import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.LitView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.F7 (StoreStep cacheWords)
open ConLecheX86.Compose.LinkF8

namespace ConLecheX86.Prove.View

variable [XHost]

/-! ## The footprint and the cache words of a node, by its kind -/

theorem two_lt_words_e (v : NodeE) : 2 < (Node.e v).words := by
  cases v <;>
    first
      | exact (by omega : (2 : Nat) < 3)
      | exact (by omega : (2 : Nat) < 4)
      | (simp only [Node.words]; split <;> omega)

theorem two_lt_words_l (v : NodeL) : 2 < (Node.l v).words := by
  cases v <;> exact (by omega : (2 : Nat) < 3)

theorem three_lt_words_const (n us : Handle) : 3 < (Node.e (.const n us)).words :=
  (by omega : (3 : Nat) < 4)

theorem two_mem_cache_e (v : NodeE) : 2 ∈ cacheWords (.e v) := by
  cases v <;> first | exact List.Mem.head _ | simp [cacheWords]

theorem two_mem_cache_l (v : NodeL) : 2 ∈ cacheWords (.l v) := by
  cases v <;> first | exact List.Mem.head _ | simp [cacheWords]

theorem three_mem_cache_const (n us : Handle) : 3 ∈ cacheWords (.e (.const n us)) := by
  first | exact List.Mem.tail _ (List.Mem.head _) | simp [cacheWords]

/-! ## The two facts a store step gives about an arena word -/

/-- The entry behind a node of the store. -/
private theorem entry_of_node? {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  have hv' : st.nodes[h]?.map Entry.node = some v := hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv'; simp at hv'
  · rw [he] at hv'; exact ⟨ent, rfl, by simpa using hv'⟩

private theorem old_entry_eq {st st' : Store} (hx : st.Ext st') {h : Handle} {ent e : Entry}
    (hn' : st'.nodes[h]? = some ent) (he : st.nodes[h]? = some e) : e = ent := by
  have h2 : st'.nodes[h]? = some e := hx.nodes h e he
  rw [hn'] at h2
  exact (Option.some.inj h2).symm

/-- **(a)** A word inside a node that the store ALREADY had is unchanged by a store step (`Grow.old` below the
arena's top; the node's footprint is below the top by `WF.span`). -/
theorem step_old_word {st st' : Store} {img img' : StoreImg} (hok : StoreImgOK st img)
    (hs : StoreStep st st' img img') {h w : Nat} {ent : Entry}
    (hn : st.nodes[h]? = some ent) (hw : w < ent.node.words) :
    img'.ws.getD (h + w) 0#64 = img.ws.getD (h + w) 0#64 := by
  have hspan : h + ent.node.words ≤ st.top := (hok.wf.span h ent hn).2
  have hlt : h + w < img.top := by
    rw [hok.top]
    exact Nat.lt_of_lt_of_le (by omega : h + w < h + ent.node.words) hspan
  exact hs.1.old (h + w) hlt

/-- **(b)** A cache word of a node that the step MADE is zero, from the clause itself, in the wording that
`StoreStep` and a level call's `LPost` share, so that both steps use this one proof. -/
theorem fresh_word_of {st st' : Store} {img' : StoreImg} (hx : st.Ext st')
    (hf : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
      ∀ w ∈ cacheWords ent.node, img'.ws.getD (h + w) 0#64 = 0#64)
    {h : Handle} {v : Node} {w : Nat}
    (hv : st'.node? h = some v) (hold : st.node? h ≠ some v) (hw : w ∈ cacheWords v) :
    img'.ws.getD (h + w) 0#64 = 0#64 := by
  obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
  have hnone : st.nodes[h]? = none := by
    rcases he : st.nodes[h]? with _ | e
    · rfl
    · exfalso
      have heq : e = ent := old_entry_eq hx hent he
      refine hold ?_
      show st.nodes[h]?.map Entry.node = some v
      rw [he, heq]
      simpa using hnode
  exact hf h ent hent hnone w (by rw [hnode]; exact hw)

/-- **(b)** A cache word of a node that the step MADE is zero. -/
theorem step_fresh_word {st st' : Store} {img img' : StoreImg} (hx : st.Ext st')
    (hs : StoreStep st st' img img') {h : Handle} {v : Node} {w : Nat}
    (hv : st'.node? h = some v) (hold : st.node? h ≠ some v) (hw : w ∈ cacheWords v) :
    img'.ws.getD (h + w) 0#64 = 0#64 :=
  fresh_word_of hx hs.2.1 hv hold hw

/-! ## The law -/

theorem law_kept_step {fe : EnvV} {img img' : StoreImg} {k : KeptW} {σ : RState} {st' : Store}
    (hk : keptOKW fe img k σ) (hok : StoreImgOK σ.store img) (hx : σ.store.Ext st')
    (hs : StoreStep σ.store st' img img') :
    keptOKW fe img' k { σ with store := st' } := by
  have hEold : ∀ h, IsE σ.store h → img'.ws.getD (h + 2) 0#64 = img.ws.getD (h + 2) 0#64 := by
    intro h hE
    obtain ⟨v, hv⟩ := hE
    obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
    exact step_old_word hok hs hent (by rw [hnode]; exact two_lt_words_e v)
  have hLold : ∀ h, IsLevelN σ.store h → img'.ws.getD (h + 2) 0#64 = img.ws.getD (h + 2) 0#64 := by
    intro h hL
    obtain ⟨v, hv⟩ := hL
    obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
    exact step_old_word hok hs hent (by rw [hnode]; exact two_lt_words_l v)
  have hCold : ∀ h, IsConstN σ.store h → img'.ws.getD (h + 3) 0#64 = img.ws.getD (h + 3) 0#64 := by
    intro h hC
    obtain ⟨n, us, hv⟩ := hC
    obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
    exact step_old_word hok hs hent (by rw [hnode]; exact three_lt_words_const n us)
  have hEnew : ∀ h, IsE st' h → ¬ IsE σ.store h → img'.ws.getD (h + 2) 0#64 = 0#64 := by
    intro h hE' hE
    obtain ⟨v, hv⟩ := hE'
    exact step_fresh_word hx hs hv (fun hc => hE ⟨v, hc⟩) (two_mem_cache_e v)
  have hLnew : ∀ h, IsLevelN st' h → ¬ IsLevelN σ.store h → img'.ws.getD (h + 2) 0#64 = 0#64 := by
    intro h hL' hL
    obtain ⟨v, hv⟩ := hL'
    exact step_fresh_word hx hs hv (fun hc => hL ⟨v, hc⟩) (two_mem_cache_l v)
  have hCnew : ∀ h, IsConstN st' h → ¬ IsConstN σ.store h → img'.ws.getD (h + 3) 0#64 = 0#64 := by
    intro h hC' hC
    obtain ⟨n, us, hv⟩ := hC'
    exact step_fresh_word hx hs hv (fun hc => hC ⟨n, us, hc⟩) (three_mem_cache_const n us)
  refine
    ⟨{ krel := hk.1.krel.grow rfl rfl rfl rfl rfl rfl hx hEold hEnew
       t89 := T89Rel.grow hk.1.t89 rfl rfl hx hCold hCnew
       t11 := T11Rel.grow hk.1.t11 rfl rfl hx hLold hLnew
       side := SideRel.congr hk.1.side rfl rfl rfl
       leqvVals := hk.1.leqvVals
       inst := hk.1.inst
       walkLen := hk.1.walkLen
       stamps := hk.1.stamps
       lrel := LocRel.of_eq hk.1.lrel rfl rfl rfl
       lbound := hk.1.lbound
       hbound := hk.1.hbound
       lbvLen := hk.1.lbvLen
       lbvFit := hk.1.lbvFit
       lbvOK := lbvOK_ext hk.1.lbvOK hok.wf hx
       geom := hk.1.geom },
     { live := ?_
       wfit := hk.2.wfit
       lsBack := ?_
       liveT89 := ?_
       liveRB := ?_
       maxNat := hk.2.maxNat
       limbLen := hk.2.limbLen
       bools := by
         obtain ⟨nil, h0, h1, h2⟩ := hk.2.bools
         exact ⟨nil, hx.node? h0, hx.node? h1, hx.node? h2⟩
       lit := ⟨ConLecheX86.Prove.View.LitBasisWk.of_step hs hk.2.lit.1, ConLecheX86.Prove.View.LitResOK.of_flags hs.natRes hs.strRes hk.2.lit.2⟩
       res := RBase.step hk.2.res hx hs.decl' hs.natRes hs.strRes hs.rbits
       lrHi := hk.2.lrHi
       llive := LocLive.of_loc hk.2.llive rfl hx }⟩
  · exact ⟨fun e sl key v hget => ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.live.1 e sl key v hget), hk.2.live.2.mono (fun _ _ h => h) hx⟩
  · intro u v hget
    obtain ⟨lu, h1, h2⟩ := hk.2.lsBack u v hget
    exact ⟨lu, ConLecheX86.Link.decodeL_ext hx h1, ConLecheX86.Link.decodeL_ext hx h2⟩
  · intro h v hor
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.liveT89 h v hor)
  · intro key v hget
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.liveRB key v hget)

/-- A level node in `viewL?`'s form is one in `node?`'s form. -/
theorem isLevelN_of_isL {st : Store} {h : Nat} (hL : ConLecheX86.Prove.Lvl.LvlC.IsL st h) :
    IsLevelN st h := by
  obtain ⟨v, hv⟩ := hL
  simp only [Store.viewL?] at hv
  split at hv
  · next l heq => exact ⟨l, heq⟩
  · exact absurd hv (by simp)

/-- And back. -/
theorem isL_of_isLevelN {st : Store} {h : Nat} (hL : IsLevelN st h) :
    ConLecheX86.Prove.Lvl.LvlC.IsL st h := by
  obtain ⟨l, hl⟩ := hL
  exact ⟨l, by simp [Store.viewL?, hl]⟩

end ConLecheX86.Prove.View
