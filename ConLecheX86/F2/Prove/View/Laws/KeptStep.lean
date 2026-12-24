import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Flush.Below.Grow2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.View.LitView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

/-! ## The footprint and the cache words of a node, by its kind, in units -/

/-- An expression node that is not 12 bytes takes at least 6 units (twice its words, at least 3). -/
theorem five_lt_units_e (v : NodeE) (hs : (Node.e v).small = false) : 5 < (Node.e v).units := by
  have h : 2 < (Node.e v).words := by
    cases v <;>
      first
        | exact (by omega : (2 : Nat) < 3)
        | exact (by omega : (2 : Nat) < 4)
        | (simp only [Node.words]; split <;> omega)
  unfold Node.units
  rw [hs]
  simp only [Bool.false_eq_true, ite_false]
  omega

/-- A level node takes 6 units. -/
theorem units_l (v : NodeL) : (Node.l v).units = 6 := by
  cases v <;> rfl

/-- A constant node takes 8 units. -/
theorem units_const (n us : Handle) : (Node.e (.const n us)).units = 8 := rfl

/-- Word 2 is a cache word of an expression node that is not 12 bytes. -/
theorem two_mem_cache2_e (v : NodeE) (hs : (Node.e v).small = false) :
    2 ∈ ConLecheX86.F2.Prove.F7.cacheWords2 (.e v) := by
  unfold ConLecheX86.F2.Prove.F7.cacheWords2
  rw [hs]
  simp only [Bool.false_eq_true, ite_false]
  cases v <;> first | exact List.Mem.head _ | simp [ConLecheX86.Prove.F7.cacheWords]

/-- Word 2 is a cache word of a level node. -/
theorem two_mem_cache2_l (v : NodeL) : 2 ∈ ConLecheX86.F2.Prove.F7.cacheWords2 (.l v) := by
  cases v <;> simp [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords]

/-- Word 3 is a cache word of a constant node. -/
theorem three_mem_cache2_const (n us : Handle) : 3 ∈ ConLecheX86.F2.Prove.F7.cacheWords2 (.e (.const n us)) := by
  simp [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords]

/-- A 64-bit word that is zero has both units zero. -/
theorem units_of_u64At_zero {us : List (BitVec 32)} {j j1 : Nat} (hj : j1 = j + 1) (h : u64At us j = 0#64) :
    us.getD j 0#32 = 0#32 ∧ us.getD j1 0#32 = 0#32 := by
  subst hj
  refine ⟨?_, ?_⟩
  · rw [← ConLecheX86.Prove.Store.WordsU.u64At_lo, h]; rfl
  · rw [← ConLecheX86.Prove.Store.WordsU.u64At_hi, h]; rfl

/-- The smallness that `smallAt` reads at a node of the store. -/
theorem small_of_smallAt {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hs : st.smallAt h = false) : v.small = false := by
  simp only [Store.smallAt, hv] at hs
  exact hs

/-! ## The two facts a store step gives about an arena unit -/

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

/-- **(a)** A unit inside a node that the store ALREADY had is unchanged by a store step (`Grow2.old` below the
arena's top; the node's footprint in units is below the top by `WF2.span`). -/
theorem step_old_word {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hs : ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img') {h j : Nat} {ent : Entry}
    (hn : st.nodes[h]? = some ent) (hj : j < ent.node.units) :
    img'.us.getD (h + j) 0#32 = img.us.getD (h + j) 0#32 := by
  have hspan : h + ent.node.units ≤ st.top := (hok.wf2.span h ent hn).2
  have hlt : h + j < img.top := by
    rw [hok.top]
    exact Nat.lt_of_lt_of_le (by omega : h + j < h + ent.node.units) hspan
  exact hs.grow.old (h + j) hlt

/-- **(b)** A cache word of a node that the step MADE is zero, from the clause itself (as a 64-bit load at unit
`h + 2 * w`). -/
theorem fresh_word_of {st st' : Store} {img' : StoreImg2} (hx : st.Ext st')
    (hf : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
      ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node, u64At img'.us (h + 2 * w) = 0#64)
    {h : Handle} {v : Node} {w : Nat}
    (hv : st'.node? h = some v) (hold : st.node? h ≠ some v) (hw : w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v) :
    u64At img'.us (h + 2 * w) = 0#64 := by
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
theorem step_fresh_word {st st' : Store} {img img' : StoreImg2} (hx : st.Ext st')
    (hs : ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img') {h : Handle} {v : Node} {w : Nat}
    (hv : st'.node? h = some v) (hold : st.node? h ≠ some v) (hw : w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v) :
    u64At img'.us (h + 2 * w) = 0#64 :=
  fresh_word_of hx hs.fresh hv hold hw

/-! ## The law -/

/-- **`kept_step`**: a store step keeps the EQUAL STATE of every kept-result table. -/
theorem law_kept_step {L2 : Lim2} {fe : EnvV} {img img' : StoreImg2} {k : KeptW} {σ : RState} {st' : Store}
    (hk : keptOKW L2 fe img k σ) (hok : StoreImgOK2 σ.store img) (hx : σ.store.Ext st')
    (hs : ConLecheX86.F2.Prove.F7.StoreStep2 σ.store st' img img') :
    keptOKW L2 fe img' k { σ with store := st' } := by
  have hEold : ∀ h, IsE σ.store h → σ.store.smallAt h = false →
      img'.us.getD (h + 4) 0#32 = img.us.getD (h + 4) 0#32 ∧
        img'.us.getD (h + 5) 0#32 = img.us.getD (h + 5) 0#32 := by
    intro h hE hsm
    obtain ⟨v, hv⟩ := hE
    obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
    have hu := five_lt_units_e v (small_of_smallAt hv hsm)
    exact ⟨step_old_word hok hs hent (by rw [hnode]; omega), step_old_word hok hs hent (by rw [hnode]; omega)⟩
  have hLold : ∀ h, ConLecheX86.Prove.View.IsLevelN σ.store h →
      img'.us.getD (h + 4) 0#32 = img.us.getD (h + 4) 0#32 := by
    intro h hL
    obtain ⟨v, hv⟩ := hL
    obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
    exact step_old_word hok hs hent (by rw [hnode, units_l]; omega)
  have hCold : ∀ h, ConLecheX86.Prove.View.IsConstN σ.store h →
      img'.us.getD (h + 6) 0#32 = img.us.getD (h + 6) 0#32 ∧
        img'.us.getD (h + 7) 0#32 = img.us.getD (h + 7) 0#32 := by
    intro h hC
    obtain ⟨n, us, hv⟩ := hC
    obtain ⟨ent, hent, hnode⟩ := entry_of_node? hv
    exact ⟨step_old_word hok hs hent (by rw [hnode, units_const]; omega),
      step_old_word hok hs hent (by rw [hnode, units_const]; omega)⟩
  have hEnew : ∀ h, IsE st' h → ¬ IsE σ.store h → st'.smallAt h = false →
      img'.us.getD (h + 4) 0#32 = 0#32 ∧ img'.us.getD (h + 5) 0#32 = 0#32 := by
    intro h hE' hE hsm
    obtain ⟨v, hv⟩ := hE'
    have h0 : u64At img'.us (h + 2 * 2) = 0#64 :=
      step_fresh_word (w := 2) hx hs hv (fun hc => hE ⟨v, hc⟩) (two_mem_cache2_e v (small_of_smallAt hv hsm))
    exact units_of_u64At_zero (by omega) (by rw [show h + 4 = h + 2 * 2 by omega]; exact h0)
  have hLnew : ∀ h, ConLecheX86.Prove.View.IsLevelN st' h → ¬ ConLecheX86.Prove.View.IsLevelN σ.store h →
      img'.us.getD (h + 4) 0#32 = 0#32 := by
    intro h hL' hL
    obtain ⟨v, hv⟩ := hL'
    have h0 : u64At img'.us (h + 2 * 2) = 0#64 :=
      step_fresh_word (w := 2) hx hs hv (fun hc => hL ⟨v, hc⟩) (two_mem_cache2_l v)
    exact (units_of_u64At_zero (j1 := h + 5) (by omega) (by rw [show h + 4 = h + 2 * 2 by omega]; exact h0)).1
  have hCnew : ∀ h, ConLecheX86.Prove.View.IsConstN st' h → ¬ ConLecheX86.Prove.View.IsConstN σ.store h →
      img'.us.getD (h + 6) 0#32 = 0#32 ∧ img'.us.getD (h + 7) 0#32 = 0#32 := by
    intro h hC' hC
    obtain ⟨n, us, hv⟩ := hC'
    have h0 : u64At img'.us (h + 2 * 3) = 0#64 :=
      step_fresh_word (w := 3) hx hs hv (fun hc => hC ⟨n, us, hc⟩) (three_mem_cache2_const n us)
    exact units_of_u64At_zero (by omega) (by rw [show h + 6 = h + 2 * 3 by omega]; exact h0)
  have hsmk : ∀ g, (σ.t1.get? g ≠ none ∨ σ.t2.get? g ≠ none) → st'.smallAt g = σ.store.smallAt g := by
    intro g hg
    have hE : IsE σ.store g := by
      rcases hg with h1 | h2
      · exact hk.1.krel.t12.t1dom g (Option.ne_none_iff_isSome.mp h1)
      · exact hk.1.krel.t12.t2dom g (Option.ne_none_iff_isSome.mp h2)
    obtain ⟨v, hv⟩ := hE
    exact ConLecheX86.F2.Prove.Kept.smallAt_grow hx hv
  have hcnt := (RState.count_law L2 σ).2.2.2.2.1 st' hsmk
  refine
    ⟨{ krel := ConLecheX86.F2.Prove.Kept.KRel.grow hk.1.krel rfl rfl hcnt.1 hcnt.2 rfl rfl rfl rfl hx hEold hEnew
       t89 := ConLecheX86.F2.Compose.LinkF8.T89Rel.grow hk.1.t89 rfl rfl hx hCold hCnew
       t11 := ConLecheX86.F2.Compose.LinkF8.T11Rel.grow hk.1.t11 rfl rfl hx hLold hLnew
       side := ConLecheX86.Compose.LinkF8.SideRel.congr hk.1.side rfl rfl rfl
       leqvVals := hk.1.leqvVals
       inst := hk.1.inst
       walkLen := hk.1.walkLen
       stamps := hk.1.stamps
       lrel := LocRel.of_eq hk.1.lrel rfl rfl rfl
       lbound := hk.1.lbound
       hbound := hk.1.hbound
       lbvLen := hk.1.lbvLen
       lbvFit := hk.1.lbvFit
       lbvOK := lbvOK_ext hk.1.lbvOK hok.wf2 hx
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
       lit := ⟨ConLecheX86.Prove.View.LitBasisWk.of_decl hs.decl' hk.2.lit.1,
         ConLecheX86.Prove.View.LitResOK.of_flags hs.natRes hs.strRes hk.2.lit.2⟩
       res := ConLecheX86.Prove.View.RBase.step hk.2.res hx hs.decl' hs.natRes hs.strRes hs.rbits
       lrHi := hk.2.lrHi
       llive := LocLive.of_loc hk.2.llive rfl hx
       mem := hk.2.mem.ext hok.wf hx hs.decl' }⟩
  · exact ⟨fun e sl key v hget => ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.live.1 e sl key v hget), hk.2.live.2.mono (fun _ _ h => h) hx⟩
  · intro u v hget
    obtain ⟨lu, h1, h2⟩ := hk.2.lsBack u v hget
    exact ⟨lu, ConLecheX86.Link.decodeL_ext hx h1, ConLecheX86.Link.decodeL_ext hx h2⟩
  · intro h v hor
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.liveT89 h v hor)
  · intro key v hget
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.liveRB key v hget)

end ConLecheX86.F2.Prove.View
