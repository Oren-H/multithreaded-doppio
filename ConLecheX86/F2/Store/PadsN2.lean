import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.PadKeep2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

def PadsZero2N (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ u, u < st.top → st.PadAt u → (∃ (h : Handle) (e : Entry), st.nodes[h]? = some e ∧ h + e.node.units = u) →
    (∃ e : Entry, st.nodes[u + 1]? = some e) → (us.getD u 0).toNat % 256 = 0

def TopEdgeZ2 (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ (h : Handle) (e : Entry), st.nodes[h]? = some e → h + e.node.units + 1 = st.top →
    (us.getD (st.top - 1) 0).toNat % 256 = 0

theorem PadsZero2.toN {st : Store} {us : List (BitVec 32)} (hz : PadsZero2 st us) : PadsZero2N st us :=
  fun u hu hp _ _ => hz u hu hp

theorem PadsZero2N.of_grow {st st' : Store} {img img' : StoreImg2} (hz : PadsZero2N st img.us)
    (hg : Grow2 img img') (htop : img.top = st.top)
    (hsub : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st'.nodes[h]? = some ent)
    (hfresh : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none → st.top ≤ h)
    (hedge : TopEdgeZ2 st img.us)
    (hnew : ∀ u, st.top ≤ u → u < st'.top → st'.PadAt u → (img'.us.getD u 0).toNat % 256 = 0) :
    PadsZero2N st' img'.us := by
  intro u hu hpad hl hr
  rcases Nat.lt_or_ge u st.top with hlt | hge
  · rw [hg.old u (by rw [htop]; exact hlt)]
    have hpad0 : st.PadAt u := ⟨hpad.1, fun h ent he hcov => hpad.2 h ent (hsub h ent he) hcov⟩
    obtain ⟨h, e, he, hend⟩ := hl
    have he0 : st.nodes[h]? = some e := by
      cases hh : st.nodes[h]? with
      | none => have := hfresh h e he hh; ((try simp only [Handle] at *); omega)
      | some e0 => have := hsub h e0 hh; rw [this] at he; cases he; rfl
    obtain ⟨e1, he1⟩ := hr
    cases hh : st.nodes[u + 1]? with
    | none =>
      have := hfresh (u + 1) e1 he1 hh
      have hz0 := hedge h e he0 (by ((try simp only [Handle] at *); omega))
      have hu1 : u = st.top - 1 := by ((try simp only [Handle] at *); omega)
      rw [hu1]; exact hz0
    | some e2 => exact hz u hlt hpad0 ⟨h, e, he0, hend⟩ ⟨e2, hh⟩
  · exact hnew u hge hu hpad

theorem PadsZero2N.intern2 {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} (hwf : st.WF2)
    (hi : st.intern2 v = some (h, st')) (hz : PadsZero2N st img.us) (hedge : TopEdgeZ2 st img.us)
    (hg : Grow2 img img')
    (htop : img.top = st.top) (hpad : Pad02 img img' h) : PadsZero2N st' img'.us := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · refine PadsZero2N.of_grow hz hg htop (fun _ _ he => he) (fun g ent he hn => by rw [hn] at he; cases he) hedge ?_
    intro u hu hu' _; exact absurd hu' (Nat.not_lt.mpr hu)
  · refine PadsZero2N.of_grow hz hg htop (intern2_sub hwf hi) ?_ hedge ?_
    · intro g ent he hn
      rw [ConLecheX86.Link.addNode2_nodes] at he
      split at he
      · rename_i hk; rw [← hk]; exact top_le_place _ _
      · rw [hn] at he; cases he
    · intro u hu hu' hpu
      have hnode : (ConLecheX86.Link.addNode2 st v).nodes[placeU st.top v]? = some ⟨v, hdrOf st v⟩ := by
        rw [ConLecheX86.Link.addNode2_nodes, if_pos rfl]
      have htop' : (ConLecheX86.Link.addNode2 st v).top = placeU st.top v + v.units := rfl
      rw [htop'] at hu'
      rcases place_eq_or_pad st.top v with hpl | ⟨_, _, hpl⟩
      · exfalso
        exact hpu.2 (placeU st.top v) ⟨v, hdrOf st v⟩ hnode
          ⟨by ((try simp only [Handle] at *); omega), by ((try simp only [Handle] at *); omega)⟩
      · rcases Nat.lt_or_ge u (st.top + 1) with h1 | h1
        · have hu0 : u = st.top := by ((try simp only [Handle] at *); omega)
          subst hu0
          have := hpad (by rw [htop]; ((try simp only [Handle] at *); omega))
          rw [htop] at this; rw [this]; rfl
        · exfalso
          exact hpu.2 (placeU st.top v) ⟨v, hdrOf st v⟩ hnode
            ⟨by ((try simp only [Handle] at *); omega), by ((try simp only [Handle] at *); omega)⟩

theorem PadsZero2N.intern2_ok {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hedge : TopEdgeZ2 st img.us) (hi : st.intern2 v = some (h, st')) (hg : Grow2 img img')
    (hpad : Pad02 img img' h) : PadsZero2N st img.us → PadsZero2N st' img'.us :=
  fun hz => PadsZero2N.intern2 hok.wf2 hi hz hedge hg hok.top hpad

theorem PadsZero2N.hot_ok {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hedge : TopEdgeZ2 st img.us) (hvg : inGen v = false) (hv : ∀ i, v ≠ .e (.bvar i))
    (hi : st.intern2 v = some (h, st')) (hg : Grow2 img img') : PadsZero2N st img.us → PadsZero2N st' img'.us :=
  fun hz => PadsZero2N.intern2 hok.wf2 hi hz hedge hg hok.top fun hlt =>
    absurd (hok.top ▸ hlt) (Nat.not_lt.mpr (intern2_le_top_small hok.wf2.toWF (small_of_not_inGen hvg hv) hi))

/-- A node that is not 12 bytes has at least two units (every node: `Node.units`). -/
theorem two_le_units (v : Node) : 2 ≤ v.units := by
  unfold Node.units; split
  · omega
  · have := Node.units_pos v; unfold Node.units at this; rename_i hs; rw [if_neg hs] at this; omega

/-- **`TopEdgeZ2` after `intern2`**: on a hit the store and the units below its top are unchanged; on a miss the
new top is the new node's end, and no node ends one unit below it. -/
theorem TopEdgeZ2.intern2 {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} (hwf : st.WF2)
    (hedge : TopEdgeZ2 st img.us) (hi : st.intern2 v = some (h, st')) (hg : Grow2 img img')
    (htop : img.top = st.top) : TopEdgeZ2 st' img'.us := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, hst⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hst]
    intro g e he hend
    rw [hg.old (st.top - 1) (by rw [htop]; ((try simp only [Handle] at *); omega))]
    exact hedge g e he hend
  · intro g e he hend
    exfalso
    have htop' : (ConLecheX86.Link.addNode2 st v).top = placeU st.top v + v.units := rfl
    rw [htop'] at hend
    rw [ConLecheX86.Link.addNode2_nodes] at he
    have hpl := top_le_place st.top v
    have hv2 := two_le_units v
    split at he
    · rename_i hk; cases he; ((try simp only [Handle] at *); omega)
    · have := (hwf.span g e he).2; ((try simp only [Handle] at *); omega)

/-! ## The chunk makers -/

theorem PadsZero2N.internP2 {st st' : Store} {v : Node} {g : Handle} {img img' : StoreImg2} (hwf : st.WF2)
    (hi : st.internP2 v = some (g, st')) (hz : PadsZero2N st img.us) (hedge : TopEdgeZ2 st img.us)
    (hg : Grow2 img img') (htop : img.top = st.top) (hpad : Pad02 img img' (placeU st.top v)) :
    PadsZero2N st' img'.us := by
  cases hx : st.index[v]? with
  | none =>
    rw [internP2_miss hx] at hi
    rcases ConLecheX86.Link.intern2_cases hi with ⟨hx', -⟩ | ⟨-, -, -, hgp, -⟩
    · rw [hx] at hx'; cases hx'
    · exact PadsZero2N.intern2 hwf hi hz hedge hg htop (hgp ▸ hpad)
  | some g0 =>
    rw [internP2_hit hx] at hi
    cases hi
    intro u _ hpad' hl hr
    obtain ⟨e1, he1⟩ := hr
    have hsp := (hwf.span (u + 1) e1 he1).2
    have hpos := Node.units_pos e1.node
    have hlt : u < st.top := by ((try simp only [Handle] at *); omega)
    rw [hg.old u (by rw [htop]; exact hlt)]
    exact hz u hlt hpad' hl ⟨e1, he1⟩

/-- **`TopEdgeZ2` after a chunk maker**: on a hit at an odd top the unit below the new top is the old top's, the pad
`Pad02` writes 0 to; at an even top, or on a miss, as `intern2`. -/
theorem TopEdgeZ2.internP2 {st st' : Store} {v : Node} {g : Handle} {img img' : StoreImg2} (hwf : st.WF2)
    (hi : st.internP2 v = some (g, st')) (hedge : TopEdgeZ2 st img.us) (hg : Grow2 img img')
    (htop : img.top = st.top) (hpad : Pad02 img img' (placeU st.top v)) : TopEdgeZ2 st' img'.us := by
  cases hx : st.index[v]? with
  | none =>
    rw [internP2_miss hx] at hi
    exact TopEdgeZ2.intern2 hwf hedge hi hg htop
  | some g0 =>
    rw [internP2_hit hx] at hi
    cases hi
    intro h e he hend
    have htop2 : (st.padTop2 v).top = placeU st.top v := rfl
    rw [htop2] at hend ⊢
    rcases place_eq_or_pad st.top v with hpl | ⟨_, _, hpl⟩
    · rw [hpl] at hend ⊢
      rw [hg.old (st.top - 1) (by rw [htop]; ((try simp only [Handle] at *); omega))]
      exact hedge h e he hend
    · rw [hpl]
      have h0 := hpad (by rw [htop, hpl]; omega)
      rw [htop] at h0
      rw [show st.top + 1 - 1 = st.top by omega, h0]
      rfl

def PadsOK2 (st : Store) (us : List (BitVec 32)) : Prop := PadsZero2N st us ∧ TopEdgeZ2 st us

/-- **The frame form**: the same store, every unit below its top unchanged. -/
theorem PadsOK2.frame {st st' : Store} {us us' : List (BitVec 32)} (hz : PadsOK2 st us) (hst : st' = st)
    (hus : ∀ u, u < st.top → us'.getD u 0 = us.getD u 0) : PadsOK2 st' us' := by
  rw [hst]
  refine ⟨fun u hu hp hl hr => ?_, fun h e he hend => ?_⟩
  · rw [hus u hu]
    exact hz.1 u hu hp hl hr
  · rw [hus (st.top - 1) (by ((try simp only [Handle] at *); omega))]
    exact hz.2 h e he hend

/-- **A maker keeps it** (`intern2` with the maker's `Pad02`). -/
theorem PadsOK2.intern2_ok {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hi : st.intern2 v = some (h, st')) (hg : Grow2 img img')
    (hpad : Pad02 img img' h) : PadsOK2 st img.us → PadsOK2 st' img'.us :=
  fun hz => ⟨PadsZero2N.intern2_ok hok hz.2 hi hg hpad hz.1, TopEdgeZ2.intern2 hok.wf2 hz.2 hi hg hok.top⟩

/-- **A hot maker keeps it** (a node that is not in the generation and not a bound variable: no pad). -/
theorem PadsOK2.hot_ok {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hvg : inGen v = false) (hv : ∀ i, v ≠ .e (.bvar i))
    (hi : st.intern2 v = some (h, st')) (hg : Grow2 img img') : PadsOK2 st img.us → PadsOK2 st' img'.us :=
  fun hz => ⟨PadsZero2N.hot_ok hok hz.2 hvg hv hi hg hz.1, TopEdgeZ2.intern2 hok.wf2 hz.2 hi hg hok.top⟩

/-- **A chunk maker keeps it** (`internP2`, hit and miss, with the post's `Pad02` at the placement). -/
theorem PadsOK2.internP2_ok {st st' : Store} {v : Node} {g : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hi : st.internP2 v = some (g, st')) (hg : Grow2 img img')
    (hpad : Pad02 img img' (placeU img.top v)) : PadsOK2 st img.us → PadsOK2 st' img'.us := by
  intro hz
  have hpad' : Pad02 img img' (placeU st.top v) := hok.top ▸ hpad
  exact ⟨PadsZero2N.internP2 hok.wf2 hi hz.1 hz.2 hg hok.top hpad',
    TopEdgeZ2.internP2 hok.wf2 hi hz.2 hg hok.top hpad'⟩

/-- **A chunk maker through `internC2` keeps it** (`PadsZero2.internC2_ok` at `PadsOK2`: a chunk node, the post's
`Pad02` at the placement `placeU img.top v`, hit and miss). -/
theorem PadsOK2.internC2_ok {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hgv : genVar v = true) (hi : st.internC2 v = some (h, st')) (hg : Grow2 img img')
    (hpad : Pad02 img img' (placeU img.top v)) : PadsOK2 st img.us → PadsOK2 st' img'.us := by
  have hcv : v.chunk2 = true := by rw [← genVar_eq_chunk2]; exact hgv
  rcases internC2_or hi with ⟨-, hc' | ⟨-, -, rfl, -⟩⟩ | ⟨-, -, -, hiP⟩
  · rw [hcv] at hc'; cases hc'
  · exact fun hz => PadsOK2.frame hz rfl (fun u hu => hg.old u (by rw [hok.top]; exact hu))
  · exact PadsOK2.internP2_ok hok hiP hg hpad

/-- **One `internC2` keeps it** (`PadsZero2.internC2` at `PadsOK2`): a fixed maker's `Pad02` at the returned handle,
a chunk maker's at the placement. -/
theorem PadsOK2.internC2 {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hok : StoreImgOK2 st img) (hi : st.internC2 v = some (h, st')) (hg : Grow2 img img')
    (hpadC : genVar v = true → Pad02 img img' (placeU img.top v))
    (hpadF : genVar v = false → Pad02 img img' h) : PadsOK2 st img.us → PadsOK2 st' img'.us := by
  cases hgv : genVar v
  · have hcv : v.chunk2 = false := by rw [← genVar_eq_chunk2]; exact hgv
    rw [internC2_fixed hcv] at hi
    exact PadsOK2.intern2_ok hok hi hg (hpadF hgv)
  · exact PadsOK2.internC2_ok hok hgv hi hg (hpadC hgv)

end ConLecheX86.Model.Store
