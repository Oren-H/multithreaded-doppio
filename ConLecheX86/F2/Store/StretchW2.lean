import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Store.PadsN2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- **From the node at `a` to the node at `b`**: node by node, a pad after a node that ends at an odd unit before a node that starts at an even one. -/
inductive Stretch (st : Store) (us : List (BitVec 32)) : Nat → Nat → Prop where
  | refl (a : Nat) : Stretch st us a a
  | node (a b : Nat) (ent : Entry) : st.nodes[a]? = some ent → Stretch st us (a + ent.node.units) b → Stretch st us a b
  | pad (a b : Nat) (ent e2 : Entry) : st.nodes[a]? = some ent → st.nodes[a + ent.node.units + 1]? = some e2 → (a + ent.node.units) % 2 = 1 →
      a + ent.node.units < st.top → (st.PadAt (a + ent.node.units) → (us.getD (a + ent.node.units) 0).toNat % 256 = 0) →
      Stretch st us (a + ent.node.units + 1) b → Stretch st us a b

theorem Stretch.grow {st st' : Store} {us us' : List (BitVec 32)} (hx : Store.Ext st st') (hk : ∀ u, u < st.top → st'.PadAt u → us'.getD u 0 = us.getD u 0)
    {a b : Nat} (h : Stretch st us a b) : Stretch st' us' a b := by
  induction h with
  | refl a => exact .refl a
  | node a b ent hn _ ih => exact .node a b ent (hx.nodes _ _ hn) ih
  | pad a b ent e2 hn hn2 hodd htop hz _ ih =>
    refine .pad a b ent e2 (hx.nodes _ _ hn) (hx.nodes _ _ hn2) hodd (Nat.lt_of_lt_of_le htop hx.top) (fun hp => ?_) ih
    rw [hk _ htop hp]
    exact hz ⟨hp.1, fun h ent hh => hp.2 h ent (hx.nodes _ _ hh)⟩

theorem Stretch.le_of {st : Store} {us : List (BitVec 32)} {a b : Nat} (h : Stretch st us a b) {eb : Entry} (_ : st.nodes[b]? = some eb) : a ≤ b := by
  induction h with
  | refl a => exact Nat.le_refl _
  | node a b ent _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih ‹_›)
  | pad a b ent _ _ _ _ _ _ _ ih => exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (ih ‹_›)

/-- **From a tiling**: from a node of a tiled range to any later one; a start at a pad gives the stretch behind the pad. -/
theorem TilesS2.stretch_aux {st : Store} (hwf : st.WF2) {us : List (BitVec 32)} {P : Nat}
    (hz : ∀ u, u < P → st.PadAt u → (∃ (h : Handle) (e : Entry), st.nodes[h]? = some e ∧ h + e.node.units = u) →
      (∃ e : Entry, st.nodes[u + 1]? = some e) → (us.getD u 0).toNat % 256 = 0)
    (hP : P ≤ st.top) {b : Nat} {eb : Entry} (hb : st.nodes[b]? = some eb) {a c : Nat} (h : TilesS2 st a c) (hc : c ≤ P) (hab : a ≤ b) (hbc : b < c) :
    (∀ ea : Entry, st.nodes[a]? = some ea → Stretch st us a b) ∧
      (st.nodes[a]? = none → a % 2 = 1 ∧ (∃ e2 : Entry, st.nodes[a + 1]? = some e2) ∧ Stretch st us (a + 1) b) := by
  induction h with
  | refl a => exact absurd (Nat.lt_of_le_of_lt hab hbc) (Nat.lt_irrefl _)
  | pad a c hodd hnone _ ih =>
    refine ⟨fun ea ha => (by rw [hnone] at ha; cases ha), fun _ => ⟨hodd, ?_⟩⟩
    have hne : a ≠ b := fun he => by rw [he, hb] at hnone; cases hnone
    obtain ⟨h1, h2⟩ := ih hc (Nat.lt_of_le_of_ne hab hne) hbc
    cases hn : st.nodes[a + 1]? with
    | none => exact absurd (h2 hn).1 (by omega)
    | some e2 => exact ⟨⟨e2, rfl⟩, h1 e2 hn⟩
  | node a c ent hn _ ih =>
    refine ⟨fun _ _ => ?_, fun h0 => (by rw [hn] at h0; cases h0)⟩
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .refl _
    · have hap := hwf.apart a ent b eb hn hb hlt
      obtain ⟨h1, h2⟩ := ih hc hap hbc
      cases hn2 : st.nodes[a + ent.node.units]? with
      | some e2 => exact .node a b ent hn (h1 e2 hn2)
      | none =>
        obtain ⟨hodd, ⟨e2, he2⟩, hs⟩ := h2 hn2
        have hltP : a + ent.node.units < P := Nat.lt_of_le_of_lt hap (Nat.lt_of_lt_of_le hbc hc)
        exact .pad a b ent e2 hn he2 hodd (Nat.lt_of_lt_of_le hltP hP) (fun hp => hz _ hltP hp ⟨a, ent, hn, rfl⟩ ⟨e2, he2⟩) hs

/-- **From a tiling**: from any node of the tiled range to any later one. -/
theorem TilesS2.stretch {st : Store} (hwf : st.WF2) {us : List (BitVec 32)} {P : Nat}
    (hz : ∀ u, u < P → st.PadAt u → (∃ (h : Handle) (e : Entry), st.nodes[h]? = some e ∧ h + e.node.units = u) →
      (∃ e : Entry, st.nodes[u + 1]? = some e) → (us.getD u 0).toNat % 256 = 0)
    (hP : P ≤ st.top) {s : Nat} (ht : TilesS2 st s P) {a b : Nat} {ea eb : Entry} (ha : st.nodes[a]? = some ea) (hb : st.nodes[b]? = some eb)
    (hsa : s ≤ a) (hab : a ≤ b) (hbP : b < P) : Stretch st us a b :=
  (TilesS2.stretch_aux hwf hz hP hb (ht.from_node hwf ha hsa (Nat.lt_of_le_of_lt hab hbP)) (Nat.le_refl _) hab hbP).1 ea ha

theorem node?_of_nodes {st : Store} {h : Nat} {e : Entry} (hn : st.nodes[h]? = some e) : st.node? h = some e.node := by unfold Store.node?; rw [hn]; rfl

theorem nodes_of_node? {st : Store} {h : Nat} {v : Node} (hn : st.node? h = some v) : ∃ e : Entry, st.nodes[h]? = some e ∧ e.node = v := by
  unfold Store.node? at hn
  obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.mp hn
  exact ⟨e, h1, h2⟩

theorem Stretch.keep {st st' : Store} {us us' : List (BitVec 32)} {P : Nat} (hn : ∀ h, h < P → st'.node? h = st.node? h) (ht : P ≤ st'.top)
    (hz : ∀ u, u < P → st'.PadAt u → (∃ (h : Handle) (e : Entry), st'.nodes[h]? = some e ∧ h + e.node.units = u) →
      (∃ e : Entry, st'.nodes[u + 1]? = some e) → (us'.getD u 0).toNat % 256 = 0)
    {a b : Nat} {eb : Entry} (h : Stretch st us a b) (hb : st.nodes[b]? = some eb) (hbP : b < P) : Stretch st' us' a b := by
  have key : ∀ (h : Nat) (e : Entry), h < P → st.nodes[h]? = some e → ∃ e' : Entry, st'.nodes[h]? = some e' ∧ e'.node = e.node :=
    fun h e hh he => nodes_of_node? ((hn h hh).trans (node?_of_nodes he))
  induction h with
  | refl a => exact .refl a
  | node a b ent he hr ih =>
    have hle := hr.le_of hb
    obtain ⟨e', h1, h2⟩ := key a ent (by omega) he
    exact .node a b e' h1 (by rw [h2]; exact ih hb hbP)
  | pad a b ent e2 he he2 hodd _ _ hr ih =>
    have hle := hr.le_of hb
    obtain ⟨e', h1, h2⟩ := key a ent (by omega) he
    obtain ⟨f', h3, _⟩ := key (a + ent.node.units + 1) e2 (by omega) he2
    refine .pad a b e' f' h1 (by rw [h2]; exact h3) (by rw [h2]; exact hodd) (by rw [h2]; omega) (fun hp => ?_) (by rw [h2]; exact ih hb hbP)
    rw [h2] at hp ⊢
    exact hz _ (by omega) hp ⟨a, e', h1, by rw [h2]⟩ ⟨f', h3⟩

/-- A node of two units or more starts where the pad would be: so nothing does. -/
theorem pad_none {st : Store} (hwf : st.WF2) {u : Nat} {e2 : Entry} (hodd : u % 2 = 1) (h2 : st.nodes[u + 1]? = some e2) : st.nodes[u]? = none := by
  cases h : st.nodes[u]? with
  | none => rfl
  | some e =>
    have h1 := hwf.apart u e (u + 1) e2 h h2 (Nat.lt_succ_self u)
    have h3 := e.node.units_pos
    cases hs : e.node.small with
    | false =>
      have h4 := hwf.parity u e h hs
      simp only [Handle] at *
      omega
    | true =>
      have h4 : e.node.units = 3 := by unfold Node.units; rw [hs]; rfl
      simp only [Handle] at *
      omega

/-- **The arena is laid out up to every node** from its first one. -/
def Laid (st : Store) (us : List (BitVec 32)) : Prop := ∀ (b : Nat) (e : Entry), st.nodes[b]? = some e → Stretch st us 2 b

/-- A tiled range that starts at an even unit starts with a node. -/
theorem TilesS2.start_node {st : Store} {a b : Nat} (h : TilesS2 st a b) (hab : a < b) (hev : a % 2 = 0) : ∃ e : Entry, st.nodes[a]? = some e := by
  cases h with
  | refl => exact absurd hab (Nat.lt_irrefl _)
  | node _ _ e he _ => exact ⟨e, he⟩
  | pad _ _ hodd _ _ => exact absurd hodd (by omega)

/-- **From a store tiled to its top** whose pads have tag byte 0. -/
theorem Laid.of_tiled {st : Store} (hwf : st.WF2) (hT : st.TiledS2 st.top) {us : List (BitVec 32)} (hp : PadsOK2 st us) : Laid st us := by
  intro b e hb
  obtain ⟨h2, h3⟩ := hwf.span b e hb
  have hlt : b < st.top := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right e.node.units_pos) h3
  obtain ⟨e0, h0⟩ := TilesS2.start_node hT (Nat.lt_of_le_of_lt h2 hlt) (by decide)
  exact TilesS2.stretch hwf hp.1 (Nat.le_refl _) hT h0 hb (Nat.le_refl _) h2 hlt

/-- **Two ways from one node**: the longer one goes on from the end of the shorter. -/
theorem Stretch.split {st : Store} (hwf : st.WF2) {us : List (BitVec 32)} {a c b : Nat} {ec eb : Entry} (hc : Stretch st us a c) (hb : Stretch st us a b)
    (hnc : st.nodes[c]? = some ec) (hnb : st.nodes[b]? = some eb) (hcb : c ≤ b) : Stretch st us c b := by
  induction hc with
  | refl a => exact hb
  | node a c ent hn hr ih =>
    have hac := hr.le_of hnc
    cases hb with
    | refl => exact absurd hcb (by have := ent.node.units_pos; simp only [Handle] at *; omega)
    | node _ _ e1 h1 h2 => rw [hn] at h1; cases h1; exact ih h2 hnc hcb
    | pad _ _ e1 e2 h1 h2 h3 _ _ h4 =>
      rw [hn] at h1; cases h1
      have h0 := pad_none hwf h3 h2
      cases hr with
      | refl => rw [h0] at hnc; cases hnc
      | node _ _ e3 h5 _ => rw [h0] at h5; cases h5
      | pad _ _ e3 _ h5 _ _ _ _ _ => rw [h0] at h5; cases h5
  | pad a c ent e2 hn hn2 hodd _ _ hr ih =>
    have hac := hr.le_of hnc
    have h0 := pad_none hwf hodd hn2
    cases hb with
    | refl => exact absurd hcb (by have := ent.node.units_pos; simp only [Handle] at *; omega)
    | pad _ _ e1 e3 h1 h2 h3 _ _ h4 => rw [hn] at h1; cases h1; exact ih h4 hnc hcb
    | node _ _ e1 h1 h2 =>
      rw [hn] at h1; cases h1
      cases h2 with
      | refl => rw [h0] at hnb; cases hnb
      | node _ _ e3 h5 _ => rw [h0] at h5; cases h5
      | pad _ _ e3 _ h5 _ _ _ _ _ => rw [h0] at h5; cases h5

/-- **The ground of the pass over a stretch**: the cursor `c` is the arena's first unit of nodes or a node; the arena is laid out up to it and up to the root `h`. -/
def PassGround (st : Store) (us : List (BitVec 32)) (c h : Nat) : Prop := (c = 2 ∨ ∃ e : Entry, st.nodes[c]? = some e) ∧ Stretch st us 2 c ∧ Stretch st us 2 h

end ConLecheX86.Model.Store
