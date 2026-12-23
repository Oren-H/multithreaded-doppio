import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

variable {st st' : Store} {b : BvarImg}

/-- A hit (`BvarOK.hit`, second form): a nonzero cell `i` names `bvar i`, and `mkBVar2` returns it with the store
unchanged. -/
theorem BvarOK.hit2 (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hi : i < 65536) (hs : b.slot i ≠ 0) :
    st.mkBVar2 i = some (b.slot i, st) := by
  have hv := hb.sound i hi hs
  have hx : st.index[Node.e (.bvar i)]? = some (b.slot i) := (hwf.index _ _).mpr hv
  unfold Store.mkBVar2 Store.internE2 Store.intern2
  rw [hx]

/-- The model's `mkBVar2` on a miss with room (`mkBVar_miss`, second form): the node is added at its placement. -/
theorem mkBVar2_miss (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hi : i < 65536) (hs : b.slot i = 0)
    (hroom : placeU st.top (.e (.bvar i)) + 6 ≤ st.cap) :
    st.mkBVar2 i = some (placeU st.top (.e (.bvar i)), ConLecheX86.Link.addNode2 st (.e (.bvar i))) := by
  have hx := hb.index_none hwf hs
  unfold Store.mkBVar2 Store.internE2 Store.intern2
  rw [hx]
  have hw : (Node.e (.bvar i)).units = 6 := rfl
  have hfit : (Node.e (.bvar i)).fits = true := by simp only [Node.fits]; exact decide_eq_true hi
  simp only [hw, hfit, Bool.true_and, decide_eq_true_eq, hroom, ite_true]
  rfl

theorem BvarOK.put2 (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hi : i < 65536) (hs : b.slot i = 0)
    (htop : placeU st.top (.e (.bvar i)) < 2 ^ 32) :
    BvarOK (ConLecheX86.Link.addNode2 st (.e (.bvar i))) (b.put i (placeU st.top (.e (.bvar i)))) := by
  have hX := ConLecheX86.Link.addNode2_ext hwf (.e (.bvar i))
  have hlen := hb.len
  have hself : (b.put i (placeU st.top (.e (.bvar i)))).slot i = placeU st.top (.e (.bvar i)) := by
    simp only [BvarImg.put, BvarImg.slot, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (show i < b.slots.length by omega), Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt htop
  have hne : ∀ j, j ≠ i → (b.put i (placeU st.top (.e (.bvar i)))).slot j = b.slot j := by
    intro j hj
    simp only [BvarImg.put, BvarImg.slot, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
  refine ⟨by simp only [BvarImg.put, List.length_set, hlen], fun j hj hsj => ?_, fun g j hg => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [hself, ConLecheX86.Link.addNode2_node_place]
    · rw [hne j hji] at hsj ⊢
      exact hX.node? (hb.sound j hj hsj)
  · rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · rename_i htg
      have hji : j = i := by
        have := Option.some.inj hg
        cases this; rfl
      subst hji; subst htg; exact hself
    · have hji : j ≠ i := by
        rintro rfl
        have h1 := (handle_bounds hwf hg).1
        have e : g = 0 := (hb.complete g j hg).symm.trans hs
        rw [e] at h1
        exact absurd h1 (by decide)
      rw [hne j hji]; exact hb.complete g j hg

end ConLecheX86.Prove.Store
