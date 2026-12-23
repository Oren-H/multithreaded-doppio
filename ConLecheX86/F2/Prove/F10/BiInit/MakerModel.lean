import ConLecheX86.F2.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.Prove.F10.BiInit.MakerModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (bi_node_of_decodeN el_words)

namespace ConLecheX86.F2.Prove.F10.BiInit

/-- `omega` after unfolding `Handle` (omega reads `Nat` facts only). -/
local macro "mwomega" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

theorem intern_lt32 {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    (hwf' : st'.WF) : h < 2 ^ 32 :=
  intern_lt32_pf hi hwf'

theorem intern_lt32C2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st'))
    (hwf' : st'.WF) : h < 2 ^ 32 :=
  intern_lt32_pfC2 hi hwf'

theorem w2_intern {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} {fl : List (Handle × Nat)}
    (hi : st.intern2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : (∃ nv, v = .n nv) → Fresh02 img img' h 2) (hw2 : NameW2 st img.us (flagT fl))
    (hfl : ∀ p ∈ fl, (st.decodeN p.1).isSome) : NameW2 st' img'.us (flagT fl) :=
  w2_intern_pf (newAt_of_intern2 hi) hok hg hf hw2 hfl

theorem w2_internC2 {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} {fl : List (Handle × Nat)}
    (hi : st.internC2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : (∃ nv, v = .n nv) → Fresh02 img img' h 2) (hw2 : NameW2 st img.us (flagT fl))
    (hfl : ∀ p ∈ fl, (st.decodeN p.1).isSome) : NameW2 st' img'.us (flagT fl) :=
  w2_intern_pf (newAt_of_internC2 hi) hok hg hf hw2 hfl

theorem declword_of_w2 {st : Store} {us : List (BitVec 32)} {fl : List (Handle × Nat)}
    (hw2 : NameW2 st us (flagT fl)) (hd : ∀ h, st.declOf h = 0) (hfl : ∀ p ∈ fl, p.2 < 256) :
    DeclWordOK2 st us :=
  declword_of_w2_pf hw2 hd hfl

theorem stoimg_set2 {st : Store} {img : StoreImg2} {h : Handle} {j : Nat} (w : BitVec 32)
    (hj : j = h + 4 ∨ j = h + 5) (hok : StoreImgOK2 st img) (hn : (st.decodeN h).isSome) :
    StoreImgOK2 st { img with us := img.us.set j w } :=
  stoimg_set2_pf w hj hok hn

theorem w2_flag {st : Store} {us : List (BitVec 32)} {fl : List (Handle × Nat)} {h b : Nat}
    (hwf : st.WF2) (hw2 : NameW2 st us (flagT fl)) (hn : (st.decodeN h).isSome) (hlen : h + 5 < us.length)
    (hb : b < 256) (hfl : ∀ p ∈ fl, p.2 < 256) :
    NameW2 st (us.set (h + 5) (putU (us.getD (h + 5) 0#32) 0 .W8 (BitVec.ofNat 8 b)))
      (flagT ((h, b) :: fl)) :=
  w2_flag_pf hwf hw2 hn hlen hb hfl

/-! ## The memo words: `ElW2` and `ConstW3` after a maker and after FLAG -/

/-- Two zero units make a zero 64-bit word. -/
theorem u64At_of_zero {us : List (BitVec 32)} {j : Nat} (h0 : us.getD j 0 = 0) (h1 : us.getD (j + 1) 0 = 0) :
    u64At us j = 0 := by
  unfold u64At; rw [h0, h1]; rfl

/-- The node at `n` of `st` from its entry. -/
theorem node?_of_nodes {st : Store} {n : Handle} {ent : Entry} (he : st.nodes[n]? = some ent) :
    st.node? n = some ent.node := by
  unfold Store.node?; rw [he]; rfl

/-- A cache word `w` (units `n + 2w`, `n + 2w + 1`) of the nodes of a kind `P` (inside the node:
`2w + 2 ≤ units`) stays 0 after a maker: an old node keeps its units (`Grow2.old`, below the old top), a new one has
the maker's `Fresh02`. -/
theorem memo_intern {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} {w : Nat}
    {P : Node → Prop} (hPw : ∀ u, P u → 2 * w + 2 ≤ u.units) (hN : NewAt st st' v h)
    (hok : StoreImgOK2 st img) (hg : Grow2 img img') (hf : P v → Fresh02 img img' h w)
    (hold : ∀ n u, st.node? n = some u → P u → u64At img.us (n + 2 * w) = 0) :
    ∀ n u, st'.node? n = some u → P u → u64At img'.us (n + 2 * w) = 0 := by
  intro n u hn hP
  obtain ⟨ent, he, hu⟩ := node?_eq_some hn
  rcases hN n ent he with hold' | ⟨rfl, hv, htop⟩
  · have hn0 : st.node? n = some u := by rw [node?_of_nodes hold', hu]
    have hsp := (hok.wf2.span n ent hold').2
    have hw := hPw u hP
    rw [← hu] at hw
    have h0 : n + 2 * w < img.top := by rw [hok.top]; mwomega
    have h1 : n + 2 * w + 1 < img.top := by rw [hok.top]; mwomega
    have := hold n u hn0 hP
    unfold u64At at this ⊢
    rw [hg.old _ h0, hg.old _ h1]
    exact this
  · have hPv : P v := by rw [← hv, hu]; exact hP
    exact hf hPv (by rw [hok.top]; exact htop)

/-- An expression or level node that is not 12 bytes takes at least six units. -/
theorem el_units (u : Node) (hu : (∃ e, u = .e e) ∨ (∃ l, u = .l l)) (hs : u.small = false) : 6 ≤ u.units := by
  have := el_words u hu
  rw [units_of_not_small2 hs]
  omega

/-- The kind `ElW2` reads: an expression or level node that is not 12 bytes. -/
abbrev ElKind (u : Node) : Prop := ((∃ e, u = .e e) ∨ (∃ l, u = .l l)) ∧ u.small = false

theorem e2_core {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} (hN : NewAt st st' v h)
    (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : ((∃ e, v = .e e) ∨ (∃ l, v = .l l)) → v.small = false → Fresh02 img img' h 2) (he2 : ElW2 st img.us) :
    ElW2 st' img'.us := by
  have H := memo_intern (P := ElKind) (w := 2) (fun u hu => el_units u hu.1 hu.2) hN hok hg
    (fun hP => hf hP.1 hP.2)
    (fun m u hm hP => by
      have hs : st.smallAt m = false := by unfold Store.smallAt; rw [hm]; exact hP.2
      rcases hP.1 with ⟨e, rfl⟩ | ⟨l, rfl⟩
      · obtain ⟨z0, z1⟩ := he2 m (Or.inl ⟨e, hm⟩) hs
        exact u64At_of_zero z0 z1
      · obtain ⟨z0, z1⟩ := he2 m (Or.inr ⟨l, hm⟩) hs
        exact u64At_of_zero z0 z1)
  intro n hn hs
  have hsm : ∀ u, st'.node? n = some u → u.small = false := fun u hu => by
    unfold Store.smallAt at hs; rw [hu] at hs; exact hs
  rcases hn with ⟨e, he⟩ | ⟨l, hl⟩
  · exact u64At_eq_zero (H n _ he ⟨Or.inl ⟨e, rfl⟩, hsm _ he⟩)
  · exact u64At_eq_zero (H n _ hl ⟨Or.inr ⟨l, rfl⟩, hsm _ hl⟩)

/-- **`ElW2` after a maker** (`st.intern2 v`): a new expression or level node that is not 12 bytes has the maker's
`Fresh02` word 2. -/
theorem e2_intern {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hi : st.intern2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : ((∃ e, v = .e e) ∨ (∃ l, v = .l l)) → v.small = false → Fresh02 img img' h 2) (he2 : ElW2 st img.us) :
    ElW2 st' img'.us :=
  e2_core (newAt_of_intern2 hi) hok hg hf he2

theorem e2_internC2 {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hi : st.internC2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : ((∃ e, v = .e e) ∨ (∃ l, v = .l l)) → v.small = false → Fresh02 img img' h 2) (he2 : ElW2 st img.us) :
    ElW2 st' img'.us :=
  e2_core (newAt_of_internC2 hi) hok hg hf he2

theorem c3_core {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} (hN : NewAt st st' v h)
    (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : (∃ n us, v = .e (.const n us)) → Fresh02 img img' h 3) (hc3 : ConstW3 st img.us) :
    ConstW3 st' img'.us := by
  have H := memo_intern (P := fun u => ∃ n us, u = .e (.const n us)) (w := 3)
    (fun u hu => by obtain ⟨_, _, rfl⟩ := hu; simp [Node.units, Node.small, Node.words])
    hN hok hg hf
    (fun m u hm hP => by
      obtain ⟨c, us, rfl⟩ := hP
      obtain ⟨z0, z1⟩ := hc3 m ⟨c, us, hm⟩
      exact u64At_of_zero z0 z1)
  intro n hn
  obtain ⟨c, us, hc⟩ := hn
  exact u64At_eq_zero (H n _ hc ⟨c, us, rfl⟩)

/-- **`ConstW3` after a maker** (`st.intern2 v`): a new constant node has the maker's `Fresh02` word 3. -/
theorem c3_intern {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hi : st.intern2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : (∃ n us, v = .e (.const n us)) → Fresh02 img img' h 3) (hc3 : ConstW3 st img.us) :
    ConstW3 st' img'.us :=
  c3_core (newAt_of_intern2 hi) hok hg hf hc3

theorem c3_internC2 {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hi : st.internC2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : (∃ n us, v = .e (.const n us)) → Fresh02 img img' h 3) (hc3 : ConstW3 st img.us) :
    ConstW3 st' img'.us :=
  c3_core (newAt_of_internC2 hi) hok hg hf hc3

/-- Units `g + i` (`i < units g`) of a live node `g` other than a live name node `h` are not units `h + 4`, `h + 5`. -/
theorem ne_name_units {st : Store} (hwf : st.WF2) {g h : Handle} {u : Node} {nv : NodeN}
    (hg : st.node? g = some u) (hh : st.node? h = some (.n nv)) (hgh : g ≠ h) {i j : Nat} (hi : i < u.units)
    (hj : j = h + 4 ∨ j = h + 5) : j ≠ g + i := by
  have hu := bi_name_units nv
  rcases Nat.lt_or_gt_of_ne hgh with hlt | hlt
  · have := gen_apart2 hwf hg hh hlt; mwomega
  · have := gen_apart2 hwf hh hg hlt; mwomega

/-- **`ElW2` after FLAG's write** of unit `h + 4` or `h + 5` of a NAME node: no expression or level node holds it. -/
theorem e2_set2 {st : Store} {us : List (BitVec 32)} {h : Handle} {j : Nat} (w : BitVec 32) (hwf : st.WF2)
    (hj : j = h + 4 ∨ j = h + 5) (hn : (st.decodeN h).isSome) (he2 : ElW2 st us) : ElW2 st (us.set j w) := by
  intro g hg hs
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  have hgh : g ≠ h := by
    rintro rfl
    rcases hg with ⟨e, he⟩ | ⟨l, hl⟩
    · rw [hnv] at he; cases he
    · rw [hnv] at hl; cases hl
  obtain ⟨u, hu, hk⟩ : ∃ u, st.node? g = some u ∧ ((∃ e, u = .e e) ∨ (∃ l, u = .l l)) := by
    rcases hg with ⟨e, he⟩ | ⟨l, hl⟩
    · exact ⟨_, he, Or.inl ⟨e, rfl⟩⟩
    · exact ⟨_, hl, Or.inr ⟨l, rfl⟩⟩
  have hsu : u.small = false := by unfold Store.smallAt at hs; rw [hu] at hs; exact hs
  have h6 := el_units u hk hsu
  obtain ⟨z0, z1⟩ := he2 g hg hs
  rw [getD_set_ne2 (ne_name_units hwf hu hnv hgh (i := 4) (by omega) hj),
    getD_set_ne2 (ne_name_units hwf hu hnv hgh (i := 5) (by omega) hj)]
  exact ⟨z0, z1⟩

/-- **`ConstW3` after FLAG's write** of unit `h + 4` or `h + 5` of a NAME node: no constant node holds it (nodes lie
apart in units). -/
theorem c3_set2 {st : Store} {us : List (BitVec 32)} {h : Handle} {j : Nat} (w : BitVec 32) (hwf : st.WF2)
    (hj : j = h + 4 ∨ j = h + 5) (hn : (st.decodeN h).isSome) (hc3 : ConstW3 st us) : ConstW3 st (us.set j w) := by
  intro g hg
  obtain ⟨c, cs, hc⟩ := hg
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  have hgh : g ≠ h := by
    rintro rfl
    rw [hnv] at hc; cases hc
  have h8 : 8 ≤ (Node.e (.const c cs)).units := by simp [Node.units, Node.small, Node.words]
  obtain ⟨z0, z1⟩ := hc3 g ⟨c, cs, hc⟩
  rw [getD_set_ne2 (ne_name_units hwf hc hnv hgh (i := 6) (by omega) hj),
    getD_set_ne2 (ne_name_units hwf hc hnv hgh (i := 7) (by omega) hj)]
  exact ⟨z0, z1⟩

end ConLecheX86.F2.Prove.F10.BiInit
