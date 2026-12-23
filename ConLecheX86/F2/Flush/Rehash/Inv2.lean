import ConLecheX86.F2.Flush.Rehash.Cuts2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-! ## Footprints -/

theorem units_not_small {v : Node} (hs : v.small = false) : v.units = 2 * v.words := by
  unfold Node.units; rw [hs]; rfl

theorem words_ge_three_e (n : NodeE) : 3 ≤ (Node.e n).words := by
  cases n <;> simp only [Node.words] <;> (try split) <;> omega

theorem units_ge_six_e {n : NodeE} (hs : (Node.e n).small = false) : 6 ≤ (Node.e n).units := by
  rw [units_not_small hs]; have := words_ge_three_e n; omega

theorem units_l (l : NodeL) : (Node.l l).units = 6 := by
  cases l <;> rfl

theorem units_const (nm us0 : Handle) : (Node.e (.const nm us0)).units = 8 := rfl

/-! ## The cut store -/

theorem cut_lt {st : Store} {P : Nat} {q : Handle} {v : Node} (hv : (cutTo st P).node? q = some v) :
    (q : Nat) < P := by
  rw [cutTo_node?] at hv
  by_cases hlt : (q : Nat) < P
  · exact hlt
  · rw [if_neg hlt] at hv; simp at hv

/-- Widening the cut across handles that hold no node changes no entry. -/
theorem cutTo_widen_nodes {st : Store} {a b : Nat} (hab : a ≤ b)
    (hgap : ∀ q : Nat, a ≤ q → q < b → st.nodes[q]? = none) (q : Nat) :
    (cutTo st b).nodes[q]? = (cutTo st a).nodes[q]? := by
  by_cases h1 : q < a
  · have h2 : q < b := by omega
    simp [cutTo, ConLecheX86.Link.restrict_nodes, h1, h2]
  · by_cases h2 : q < b
    · simp [cutTo, ConLecheX86.Link.restrict_nodes, h1, h2, hgap q (by omega) h2]
    · simp [cutTo, ConLecheX86.Link.restrict_nodes, h1, h2]

theorem cutTo_widen_node? {st : Store} {a b : Nat} (hab : a ≤ b)
    (hgap : ∀ q : Nat, a ≤ q → q < b → st.nodes[q]? = none) (q : Nat) :
    (cutTo st b).node? q = (cutTo st a).node? q := by
  unfold ConLecheX86.Model.Store.node?
  rw [cutTo_widen_nodes hab hgap q]

theorem cutTo_resBit_lt {st : Store} {i q : Nat} (h : q < i) : (cutTo st i).resBit q = st.resBit q := by
  simp [cutTo, ConLecheX86.Link.restrict_resBit, h]

/-! ## Carrying the facts between stores that decode alike -/

theorem ArenaOK2.congr {A B : Store} {us : List (BitVec 32)} (h : ArenaOK2 A us) (hcap : B.cap = A.cap)
    (hn : ∀ g : Handle, B.nodes[g]? = A.nodes[g]?)
    (hr : ∀ g : Handle, B.nodes[g]? ≠ none → B.resBit g = A.resBit g) : ArenaOK2 B us where
  len := by rw [hcap]; exact h.len
  unit0 := h.unit0
  unit1 := h.unit1
  node := fun g ent hg => by
    have hg' : A.nodes[g]? = some ent := by rw [← hn]; exact hg
    have hres : B.resBit g = A.resBit g := hr g (by rw [hg]; exact Option.some_ne_none ent)
    rw [hres]
    exact h.node g ent hg'
  fvr := fun g ent hg => h.fvr g ent (by rw [← hn]; exact hg)

theorem PayloadOK2.congr {A B : Store} {us : List (BitVec 32)} (h : PayloadOK2 A us)
    (he : ∀ g : Handle, B.node? g = A.node? g) : PayloadOK2 B us where
  fixW2 := fun g v hv hf => h.fixW2 g v ((he g).symm.trans hv) hf
  key2 := fun g v hv hk => h.key2 g v ((he g).symm.trans hv) hk
  bigLink2 := fun g n hv hb => h.bigLink2 g n ((he g).symm.trans hv) hb
  natBit2 := fun g v hv => h.natBit2 g v ((he g).symm.trans hv)

theorem TablesCut2.congr {A B : Store} {img0 img : StoreImg2} {g0 g : GenImg}
    (h : TablesCut2 A img0 img g0 g) (he : ∀ q : Handle, A.node? q = B.node? q) :
    TablesCut2 B img0 img g0 g :=
  { h with
    tapp := h.tapp.congr (fun q => (he q).symm)
    tlam := h.tlam.congr (fun q => (he q).symm)
    tpi := h.tpi.congr (fun q => (he q).symm)
    tgen := h.tgen.congr (fun q => (he q).symm) }

/-- No node at `h`: the count is the same one handle on. -/
theorem nodeCount_pad {st : Store} {h : Nat} (hn : st.nodes[h]? = none) (p : Node → Bool) :
    nodeCount st (h + 1) p = nodeCount st h p := by
  have h0 : st.node? h = none := by
    unfold ConLecheX86.Model.Store.node?; rw [hn]; rfl
  rw [nodeCount_succ, h0]
  simp

/-! ## The tiling with pads -/

theorem Tiles2.le {st : Store} {us : List (BitVec 32)} {a b : Nat} (h : Tiles2 st us a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | node a b ent _ _ ih => have := Node.units_pos ent.node; omega
  | pad a b _ _ _ _ ih => omega

theorem Tiles2.snoc_pad {st : Store} {us : List (BitVec 32)} {a b : Nat} (ht : Tiles2 st us a b)
    (hodd : b % 2 = 1) (hn : st.nodes[b]? = none) (htag : (us.getD b 0).toNat % 256 = 0) :
    Tiles2 st us a (b + 1) := by
  revert hodd hn htag
  induction ht with
  | refl a => intro hodd hn htag; exact Tiles2.pad a (a + 1) hodd hn htag (Tiles2.refl _)
  | node a b ent he _ ih => intro hodd hn htag; exact Tiles2.node a (b + 1) ent he (ih hodd hn htag)
  | pad a b h1 h2 h3 _ ih => intro hodd hn htag; exact Tiles2.pad a (b + 1) h1 h2 h3 (ih hodd hn htag)

theorem Tiles2.snoc_node {st : Store} {us : List (BitVec 32)} {a b : Nat} {ent : Entry}
    (ht : Tiles2 st us a b) (hn : st.nodes[b]? = some ent) : Tiles2 st us a (b + ent.node.units) := by
  revert hn
  induction ht with
  | refl a => intro hn; exact Tiles2.node a _ ent hn (Tiles2.refl _)
  | node a b e he _ ih => intro hn; exact Tiles2.node a _ e he (ih hn)
  | pad a b h1 h2 h3 _ ih => intro hn; exact Tiles2.pad a _ h1 h2 h3 (ih hn)

/-- At a unit with no node, the tiling has a pad. -/
theorem Tiles2.at_pad {st : Store} {us : List (BitVec 32)} {a b : Nat} (ht : Tiles2 st us a b) (hlt : a < b)
    (hn : st.nodes[a]? = none) : a % 2 = 1 ∧ (us.getD a 0).toNat % 256 = 0 ∧ Tiles2 st us (a + 1) b := by
  cases ht with
  | refl => omega
  | node _ _ e he _ => rw [hn] at he; cases he
  | pad _ _ h1 _ h3 hr => exact ⟨h1, h3, hr⟩

/-- At a node, the tiling steps over it. -/
theorem Tiles2.at_node {st : Store} {us : List (BitVec 32)} {a b : Nat} {ent : Entry} (ht : Tiles2 st us a b)
    (hlt : a < b) (hn : st.nodes[a]? = some ent) : Tiles2 st us (a + ent.node.units) b := by
  cases ht with
  | refl => omega
  | node _ _ e he hr =>
    rw [hn] at he
    obtain rfl := Option.some.inj he
    exact hr
  | pad _ _ _ h2 _ _ => rw [hn] at h2; cases h2

/-! ## Units that are kept -/

theorem u64At_congr {us us' : List (BitVec 32)} {j : Nat} (h0 : us'.getD j 0 = us.getD j 0)
    (h1 : us'.getD (j + 1) 0 = us.getD (j + 1) 0) : u64At us' j = u64At us j := by
  unfold u64At; rw [h0, h1]

theorem hdrAt_congr {us us' : List (BitVec 32)} {j : Nat} (h0 : us'.getD j 0 = us.getD j 0) :
    hdrAt us' j = hdrAt us j := by
  unfold hdrAt; rw [h0]

/-- `FieldsOK2` reads units at or above the node only. -/
theorem FieldsOK2.congr_ge {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (heq : ∀ j, h ≤ j → us'.getD j 0 = us.getD j 0) (hf : FieldsOK2 us h v) : FieldsOK2 us' h v := by
  have hu : ∀ c, u64At us' (h + c) = u64At us (h + c) := fun c =>
    u64At_congr (heq _ (by omega)) (heq _ (by omega))
  have hg : ∀ c, us'.getD (h + c) 0 = us.getD (h + c) 0 := fun c => heq _ (by omega)
  cases v with
  | e e => cases e <;> simp only [FieldsOK2, hu, hg, Nat.add_assoc] at hf ⊢ <;> exact hf
  | l l => cases l <;> simp only [FieldsOK2, hu, hg, Nat.add_assoc] at hf ⊢ <;> exact hf
  | ls hs => simp only [FieldsOK2, hu, hg, Nat.add_assoc] at hf ⊢; exact hf
  | n nm => cases nm <;> simp only [FieldsOK2, hu, hg, Nat.add_assoc] at hf ⊢ <;> exact hf
  | s x => simp only [FieldsOK2, hu, hg, Nat.add_assoc] at hf ⊢; exact hf
  | bs x => simp only [FieldsOK2, hu, hg, Nat.add_assoc] at hf ⊢; exact hf

/-! ## The arena cut moves over units that are not written -/

theorem ArenaCut2.extend {st : Store} {a b sb : Nat} {us us' : List (BitVec 32)}
    (hA : ArenaCut2 (cutTo st a) a sb us us') (hab : a ≤ b)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < a → q + e.node.units ≤ a)
    (hgap : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → a ≤ q → q < b → e.node.small = true) :
    ArenaCut2 (cutTo st b) b sb us us' := by
  have hk : ∀ j, a ≤ j → us'.getD j 0 = us.getD j 0 := hA.high
  have hku : ∀ j, a ≤ j → u64At us' j = u64At us j := fun j hj =>
    u64At_congr (hk j hj) (hk (j + 1) (by omega))
  have hnar : ∀ (q : Handle) (v : Node), (cutTo st b).node? q = some v → q < a →
      (cutTo st a).node? q = some v := fun q v hv hq => cut_narrow hq hv
  refine
    { len := hA.len
      high := ?_
      low := ?_
      hdr := ?_
      w1 := ?_
      w3 := ?_
      chunk := ?_
      decl := ?_
      big := ?_
      hdrHi := ?_
      kids := ?_
      nodes := ?_ }
  · intro j hj; exact hk j (by omega)
  · intro j hj
    rcases Nat.lt_or_ge j a with h1 | h1
    · exact hA.low j h1
    · rw [hk j h1]; exact Or.inl rfl
  · intro q v hv
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.hdr q v (hnar q v hv h1)
    · exact hk q h1
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.w1 q v (hnar q v hv h1) hs
    · exact hku _ (by omega)
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.w3 q v (hnar q v hv h1) hs
    · exact hku _ (by omega)
  · intro q v hv hs j hj
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.chunk q v (hnar q v hv h1) hs j hj
    · exact hku _ (by omega)
  · intro q nm hv
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.decl q nm (hnar q _ hv h1)
    · exact hku _ (by omega)
  · intro q n hv hn
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.big q n (hnar q _ hv h1) hn
    · exact hku _ (by omega)
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.hdrHi q v (hnar q v hv h1) hs
    · exact hk _ (by omega)
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.kids q v (hnar q v hv h1) hs
    · exact ⟨hk _ (by omega), hk _ (by omega)⟩
  · intro q
    refine { cache2 := ?_, cache2lo := ?_, cache3 := ?_ }
    · intro n hv hs hlt
      obtain ⟨e, he, hen⟩ := cut_entry hv
      rcases Nat.lt_or_ge q a with h1 | h1
      · have hb := hbelow q e he h1
        have h6 : 6 ≤ e.node.units := by rw [hen]; exact units_ge_six_e hs
        exact (hA.nodes q).cache2 n (hnar q _ hv h1) hs (by ((try simp only [Handle] at *); omega))
      · have hsm := hgap q e he h1 (cut_lt hv)
        rw [hen, hs] at hsm; cases hsm
    · intro l hv hlt
      obtain ⟨e, he, hen⟩ := cut_entry hv
      rcases Nat.lt_or_ge q a with h1 | h1
      · have hb := hbelow q e he h1
        have h6 : e.node.units = 6 := by rw [hen]; exact units_l l
        exact (hA.nodes q).cache2lo l (hnar q _ hv h1) (by ((try simp only [Handle] at *); omega))
      · have hsm := hgap q e he h1 (cut_lt hv)
        rw [hen] at hsm; cases hsm
    · intro nm us0 hv hlt
      obtain ⟨e, he, hen⟩ := cut_entry hv
      rcases Nat.lt_or_ge q a with h1 | h1
      · have hb := hbelow q e he h1
        have h8 : e.node.units = 8 := by rw [hen]; exact units_const nm us0
        exact (hA.nodes q).cache3 nm us0 (hnar q _ hv h1) (by ((try simp only [Handle] at *); omega))
      · have hsm := hgap q e he h1 (cut_lt hv)
        rw [hen] at hsm; cases hsm

/-! ## The two steps that write nothing -/

/-- **A pad at the walk's handle moves the invariant on by one unit**. Nothing is written, no table changes. -/
theorem ScanInv2.step_pad {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg}
    (hs : ScanInv2 st sb h h img0 img g0 g) (hA0 : ArenaOK2 st img0.us)
    (hn : st.nodes[h]? = none) (hodd : h % 2 = 1) (htag : (img0.us.getD h 0).toNat % 256 = 0) :
    ScanInv2 st sb (h + 1) (h + 1) img0 img g0 g := by
  have hgap : ∀ q : Nat, h ≤ q → q < h + 1 → st.nodes[q]? = none := by
    intro q h1 h2
    have : q = h := by omega
    rw [this]; exact hn
  have hn' := cutTo_widen_nodes (Nat.le_succ h) hgap
  have he := cutTo_widen_node? (Nat.le_succ h) hgap
  have hhigh : ∀ j, h + 1 ≤ j → img.us.getD j 0 = img0.us.getD j 0 := fun j hj => hs.arena.high j (by omega)
  refine
    { tables := hs.tables.congr (fun q => (he q).symm)
      room := ?_
      tiled := Tiles2.snoc_pad hs.tiled hodd hn htag
      below := ?_
      arena := ?_
      arena_ok := ?_
      payload := PayloadOK2.congr hs.payload he
      arena_at := ?_
      top := hs.top
      limit := hs.limit }
  · obtain ⟨c1, c2, c3, c4, l1, l2, l3, l4⟩ := hs.room
    exact ⟨by rw [c1]; exact (enterCount_pad hn _).symm, by rw [c2]; exact (enterCount_pad hn _).symm,
      by rw [c3]; exact (enterCount_pad hn _).symm, by rw [c4]; exact (genEnterCount_pad hn).symm, l1, l2, l3, l4⟩
  · intro q e hq hlt
    rcases Nat.lt_or_ge q h with h1 | h1
    · have := hs.below q e hq h1; ((try simp only [Handle] at *); omega)
    · have : q = h := by ((try simp only [Handle] at *); omega)
      rw [this, hn] at hq; cases hq
  · refine hs.arena.extend (Nat.le_succ h) hs.below ?_
    intro q e hq h1 h2
    rw [hgap q h1 h2] at hq; cases hq
  · refine ArenaOK2.congr hs.arena_ok rfl hn' ?_
    intro q hq
    have hlt : q < h + 1 := by
      rcases Nat.lt_or_ge q (h + 1) with hc | hc
      · exact hc
      · exfalso
        apply hq
        simp [cutTo, ConLecheX86.Link.restrict_nodes, Nat.not_lt.mpr hc]
    have hne : q ≠ h := by
      intro hqh
      apply hq
      rw [hqh, cutTo_widen_nodes (Nat.le_succ h) hgap h]
      simp [cutTo, ConLecheX86.Link.restrict_nodes]
    rw [cutTo_resBit_lt hlt, cutTo_resBit_lt (show q < h by ((try simp only [Handle] at *); omega))]
  · intro ent hent
    obtain ⟨hh, hf⟩ := hA0.node (h + 1) ent hent
    refine ⟨?_, FieldsOK2.congr_ge (fun j hj => hhigh j hj) hf⟩
    rw [hdrAt_congr (hhigh (h + 1) (Nat.le_refl _))]
    exact hh

/-- **At a 12-byte node the arena cut widens over its three units**, nothing written. The tables and the arena's other facts stay at `h`. -/
theorem ScanInv2.widen_small {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    (hs : ScanInv2 st sb h h img0 img g0 g) (hwf : st.WF2) (hP : st.nodes[h]? = some ent)
    (hsm : ent.node.small = true) :
    ScanInv2 st sb h (h + 3) img0 img g0 g :=
  { hs with
    arena := by
      refine hs.arena.extend (Nat.le_add_right h 3) hs.below ?_
      intro q e hq h1 h2
      rcases Nat.lt_or_ge h q with h3 | h3
      · have hap := hwf.apart h ent q e hP hq h3
        have hu : ent.node.units = 3 := by unfold Node.units; rw [hsm]; rfl
        ((try simp only [Handle] at *); omega)
      · have : q = h := by ((try simp only [Handle] at *); omega)
        rw [this, hP] at hq
        obtain rfl := Option.some.inj hq
        exact hsm }

end ConLecheX86.F2.Flush.Rehash
