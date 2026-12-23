import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Roots.R02Intern
import ConLecheX86.Prove.F5c.ILPGoFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)

namespace ConLecheX86.F2.Prove.F5c.ILPGo

/-! ## Store steps -/

namespace Facts

/-- `Grow2` composes. -/
theorem grow_comp {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := Grow2.trans h1 h2

theorem cacheWords2_units (v : Node) (w : Nat) (hw : w ∈ cacheWords2 v) : 2 * w + 1 < v.units := by
  unfold cacheWords2 at hw
  cases hs : v.small
  · rw [hs] at hw
    have := ConLecheX86.Prove.F5c.ILPGo.Facts.cacheWords_lt v w hw
    unfold Node.units; rw [hs]; simp only [Bool.false_eq_true, ite_false]; omega
  · rw [hs] at hw; simp at hw

/-- The units below the old top, read as a 64-bit value, are kept by a grown image. -/
theorem u64At_grow {img img' : StoreImg2} (hg : Grow2 img img') {j : Nat} (hj : j + 1 < img.top) :
    u64At img'.us j = u64At img.us j := by
  unfold u64At
  rw [hg.old j (by omega), hg.old (j + 1) hj]

end Facts

open Facts

theorem StoreStep.refl (st : Store) (img : StoreImg2) : StoreStep2 st st img img :=
  ⟨Grow2.refl img, fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (Option.some_ne_none _), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl st⟩

theorem StoreStep.trans {a b c : Store} {ia ib ic : StoreImg2} (h1 : StoreStep2 a b ia ib) (hok : StoreImgOK2 b ib)
    (hx : Ext b c) (h2 : StoreStep2 b c ib ic) (hxab : Ext a b) : StoreStep2 a c ia ic := by
  obtain ⟨g1, f1, d1⟩ := h1
  obtain ⟨g2, f2, d2⟩ := h2
  refine ⟨grow_comp g1 g2, ?_, d2.1.trans d1.1, d2.2.1.trans d1.2.1, d2.2.2.1.trans d1.2.2.1,
    ConLecheX86.Prove.View.StoreStepR.trans hxab d1.1 d1.2.1 d1.2.2.1 d1.2.2.2 d2.2.2.2⟩
  intro g ent hc ha w hw
  cases hb : b.nodes[g]? with
  | none => exact f2 g ent hc hb w hw
  | some ent' =>
    have e : ent' = ent := Option.some.inj ((hx.nodes g ent' hb).symm.trans hc)
    subst e
    have hspan : g + ent'.node.units ≤ b.top := (hok.wf2.span g ent' hb).2
    have hwl := cacheWords2_units ent'.node w hw
    have hlt : g + 2 * w + 1 < ib.top := by
      rw [hok.top, Nat.add_assoc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hwl g) hspan
    exact (u64At_grow g2 hlt).trans (f1 g ent' hb ha w hw)

/-- A maker call that interned the expression node `v` by the makers' model (`intern2`): the image grew, the made
node's cache words are 0 (`Fresh02` for every word of `cacheWords2`). -/
theorem StoreStep.of_intern {st st' : Store} {img img' : StoreImg2} {v : NodeE} {r : Handle} (hwf : st.WF)
    (hk : st.KidsOK (.e v)) (hok : StoreImgOK2 st img) (hi : st.intern2 (.e v) = some (r, st'))
    (hg : Grow2 img img') (hf : ∀ w ∈ cacheWords2 (.e v), Fresh02 img img' r w) : StoreStep2 st st' img img' := by
  refine ⟨hg, ?_, ?_⟩
  · intro g ent h1 h2 w hw
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, hr, rfl⟩
    · rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)
    · rw [ConLecheX86.Link.addNode2_nodes] at h1
      by_cases e : placeU st.top (.e v) = g
      · rw [if_pos e] at h1
        obtain rfl := Option.some.inj h1
        subst e
        have := hf w hw (by rw [hok.top, hr]; exact top_le_place st.top _)
        rw [hr] at this
        exact this
      · rw [if_neg e] at h1; rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)
  · have hR := ConLecheX86.F2.Prove.View.storeStepR_intern hwf hk hi
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, hR⟩

/-- The same for a level-list node by `st_mk_llist`'s model (`internLsC2`: no cache words; a hit may move the
top). -/
theorem StoreStep.of_internLs {st st' : Store} {img img' : StoreImg2} {hs : List Handle} {r : Handle} (hwf : st.WF)
    (hk : st.KidsOK (.ls hs)) (hi : st.internLsC2 hs = some (r, st')) (hg : Grow2 img img') :
    StoreStep2 st st' img img' := by
  have hi' : st.internC2 (.ls hs) = some (r, st') := hi
  refine ⟨hg, ?_, ?_⟩
  · intro g ent h1 h2 w hw
    rcases internC2_cases hi' with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
    · rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)
    · rw [hitSt_nodes] at h1; rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)
    · rw [ConLecheX86.Link.addNode2_nodes] at h1
      by_cases e : placeU st.top (.ls hs) = g
      · rw [if_pos e] at h1
        obtain rfl := Option.some.inj h1
        simp [cacheWords2, ConLecheX86.Prove.F7.cacheWords] at hw
      · rw [if_neg e] at h1; rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)
  · have hR := ConLecheX86.F2.Prove.View.storeStepR_internC2 hwf hk hi'
    rcases internC2_cases hi' with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, hR⟩

/-! ## The lists carry over to a grown store -/

theorem lvOK_of_OK {L : ConLecheX86.Prove.F5c.LPLists} {st : Store} {img : StoreImg2} {n : Nat}
    (h : ConLecheX86.F2.Prove.F5c.LPLists.OK L st img n) :
    ConLecheX86.Prove.F5c.LvOK L.ksL L.vsL st = true := by
  obtain ⟨h1, -, -, h4, -⟩ := h
  show (L.vsL.take (min L.ksL.length L.vsL.length)).all (fun v => (st.decodeL v).isSome) = true
  rw [← h1]
  exact List.all_eq_true.mpr h4

namespace Facts

theorem holds_grow {img img' : StoreImg2} (hg : Grow2 img img') {xws : List (BitVec 64)} {n : Nat}
    {L : List Handle} : ∀ (l : ConLecheX86.Prove.F5c.ULoc),
      ConLecheX86.F2.Prove.F5c.ULoc.Holds img.us img.top xws n L l →
      ConLecheX86.F2.Prove.F5c.ULoc.Holds img'.us img'.top xws n L l
  | .arena q, h => by
    have h1 : q + n ≤ img.top := h.1
    have h2 : ∀ i, i < n → (img.us.getD (q + i) 0).toNat = L.getD i 0 := h.2
    refine ⟨by have := hg.top; omega, fun i hi => ?_⟩
    rw [hg.old _ (by omega)]
    exact h2 i hi
  | .ext _, h => h
  | .ro _ _ _, h => h
  | .buf _ _, h => h

end Facts

theorem LPLists.OK.step {L : ConLecheX86.Prove.F5c.LPLists} {st st' : Store} {img img' : StoreImg2} {n : Nat}
    (h : ConLecheX86.F2.Prove.F5c.LPLists.OK L st img n) (hg : Grow2 img img') (hx : Ext st st') :
    ConLecheX86.F2.Prove.F5c.LPLists.OK L st' img' n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, holds_grow hg _ h2, holds_grow hg _ h3,
    fun v hv => ConLecheX86.Link.isSome_decodeL_ext hx (h4 v hv), h5⟩

end ConLecheX86.F2.Prove.F5c.ILPGo
