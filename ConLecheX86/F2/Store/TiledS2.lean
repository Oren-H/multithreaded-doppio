import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- `TilesS2 st a b`: units `[a, b)` are, end to end, the store's nodes (a node at `a` steps to `a + units`) and
pads (an odd unit where no node starts; it steps to `a + 1`). `Tiles2` without the arena units. -/
inductive TilesS2 (st : Store) : Nat → Nat → Prop where
  | refl (a : Nat) : TilesS2 st a a
  | node (a b : Nat) (ent : Entry) : st.nodes[a]? = some ent → TilesS2 st (a + ent.node.units) b → TilesS2 st a b
  | pad (a b : Nat) : a % 2 = 1 → st.nodes[a]? = none → TilesS2 st (a + 1) b → TilesS2 st a b

/-- **The store fact the fold carries for the flush, second form**: nodes and pads tile units `[2, PT)`. -/
def TiledS2 (st : Store) (PT : Nat) : Prop := TilesS2 st 2 PT

/-- **Every pad below the top has tag byte 0** in the units `us` (a maker writes 0 at the pad before placing:
`st_gen_fix.s:144`; nothing writes below the top afterwards). -/
def PadsZero2 (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ u, u < st.top → st.PadAt u → (us.getD u 0).toNat % 256 = 0

theorem TilesS2.le {st : Store} {a b : Nat} (h : TilesS2 st a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | node a b ent _ _ ih => omega
  | pad a b _ _ _ ih => omega

/-- `intern2` keeps every old node. -/
theorem intern2_sub {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2) (hi : st.intern2 v = some (h, st')) :
    ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → st'.nodes[g]? = some ent := by
  intro g ent he
  unfold intern2 at hi
  split at hi
  · cases hi; exact he
  · split at hi
    · cases hi
      have hspan := hwf.span g ent he
      have hpl := top_le_place st.top v
      have hup := Node.units_pos ent.node
      have hne : placeU st.top v ≠ g := by ((try simp only [Handle] at *); omega)
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, hne, ite_false]
      exact he
    · cases hi

/-- **The frame form**: a step that leaves the store as it was and every unit below
its top as it was keeps the pads zero. Every site that writes no pad unit pays `WholeRep.pads` by this lemma. -/
theorem PadsZero2.frame {st st' : Store} {us us' : List (BitVec 32)} (hz : PadsZero2 st us) (hst : st' = st)
    (hus : ∀ u, u < st.top → us'.getD u 0 = us.getD u 0) : PadsZero2 st' us' := by
  subst hst
  intro u hu hpad
  rw [hus u hu]
  exact hz u hu hpad

end ConLecheX86.Model.Store
