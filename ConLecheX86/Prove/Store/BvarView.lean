import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

/-- The machine image of the bvar table: its base address and its 65,536 cells. -/
structure BvarImg where
  base : BitVec 64
  slots : List (BitVec 32)

namespace BvarImg
/-- The handle in cell `i` (`0` = not made). -/
def slot (b : BvarImg) (i : Nat) : Nat := (b.slots.getD i 0).toNat
/-- The machine's miss path: cell `i` gets handle `h`. -/
def put (b : BvarImg) (i h : Nat) : BvarImg := { b with slots := b.slots.set i (BitVec.ofNat 32 h) }
end BvarImg

/-- The cells of the bvar table: the state-block word `S_BVAR_BASE` (384) and the table itself. -/
def BvarCells (S : BitVec 64) (b : BvarImg) : SepProp :=
  ((S + 384#64) ↦₆₄ b.base) ∗ (b.base ↦₃₂* b.slots)

/-- The table stands for the store's bvar nodes: 65,536 cells; a nonzero cell `i` names the node `bvar i`; every
`bvar i` node of the store is in cell `i`. -/
structure BvarOK (st : Store) (b : BvarImg) : Prop where
  len : b.slots.length = 65536
  sound : ∀ i, i < 65536 → b.slot i ≠ 0 → st.node? (b.slot i) = some (.e (.bvar i))
  complete : ∀ (h : Handle) (i : Nat), st.node? h = some (.e (.bvar i)) → b.slot i = h

variable {st st' : Store} {b : BvarImg}

/-- **Every maker of another kind keeps the bvar table**: an intern of a node that is not a bvar node. -/
theorem BvarOK.of_intern (hwf : st.WF) (hb : BvarOK st b) {v : Node} (hv : ∀ i, v ≠ .e (.bvar i))
    {h : Handle} (hi : st.intern v = some (h, st')) : BvarOK st' b := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · have hX := ConLecheX86.Link.addNode_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

theorem BvarOK.of_mkApp (hwf : st.WF) (hb : BvarOK st b) {f a h : Handle}
    (hi : st.mkApp f a = some (h, st')) : BvarOK st' b :=
  hb.of_intern hwf (fun _ e => by cases e) hi

theorem BvarOK.of_mkLam (hwf : st.WF) (hb : BvarOK st b) {t c h : Handle}
    (hi : st.mkLam t c = some (h, st')) : BvarOK st' b :=
  hb.of_intern hwf (fun _ e => by cases e) hi

theorem BvarOK.of_mkForallE (hwf : st.WF) (hb : BvarOK st b) {t c h : Handle}
    (hi : st.mkForallE t c = some (h, st')) : BvarOK st' b :=
  hb.of_intern hwf (fun _ e => by cases e) hi

theorem BvarOK.of_mkLetE (hwf : st.WF) (hb : BvarOK st b) {t v c h : Handle}
    (hi : st.mkLetE t v c = some (h, st')) : BvarOK st' b :=
  hb.of_intern hwf (fun _ e => by cases e) hi

theorem BvarOK.of_mkProj (hwf : st.WF) (hb : BvarOK st b) {sn e h : Handle} {i : Nat}
    (hi : st.mkProj sn i e = some (h, st')) : BvarOK st' b :=
  hb.of_intern hwf (fun _ e => by cases e) hi

/-! ## The bvar maker's two outcomes -/

/-- A hit: a nonzero cell `i` names `bvar i`, and `mkBVar` returns it with the store unchanged. -/
theorem BvarOK.hit (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hi : i < 65536) (hs : b.slot i ≠ 0) :
    st.mkBVar i = some (b.slot i, st) := by
  have hv := hb.sound i hi hs
  have hx : st.index[Node.e (.bvar i)]? = some (b.slot i) := (hwf.index _ _).mpr hv
  unfold Store.mkBVar Store.internE Store.intern
  rw [hx]

/-- A miss: cell `i` is empty, so no node of the store is `bvar i`. -/
theorem BvarOK.index_none (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hs : b.slot i = 0) :
    st.index[Node.e (.bvar i)]? = none := by
  cases hx : st.index[Node.e (.bvar i)]? with
  | none => rfl
  | some h =>
    have hv := (hwf.index _ _).mp hx
    have h1 := (handle_bounds hwf hv).1
    have e : h = 0 := (hb.complete h i hv).symm.trans hs
    rw [e] at h1
    exact absurd h1 (by decide)

/-- The model's `mkBVar` on a miss with room: the node is added at `top`. -/
theorem mkBVar_miss (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hi : i < 65536) (hs : b.slot i = 0)
    (hroom : st.top + 3 ≤ st.cap) :
    st.mkBVar i = some (st.top, ConLecheX86.Link.addNode st (.e (.bvar i))) := by
  have hx := hb.index_none hwf hs
  unfold Store.mkBVar Store.internE Store.intern
  rw [hx]
  have hw : (Node.e (.bvar i)).words = 3 := rfl
  have hfit : (Node.e (.bvar i)).fits = true := by simp only [Node.fits]; exact decide_eq_true hi
  simp only [hw, hfit, Bool.true_and, decide_eq_true_eq, hroom, ite_true]
  rfl

theorem BvarOK.put (hwf : st.WF) (hb : BvarOK st b) {i : Nat} (hi : i < 65536) (hs : b.slot i = 0)
    (htop : st.top < 2 ^ 32) :
    BvarOK (ConLecheX86.Link.addNode st (.e (.bvar i))) (b.put i st.top) := by
  have hX := ConLecheX86.Link.addNode_ext hwf (.e (.bvar i))
  have hlen := hb.len
  have hself : (b.put i st.top).slot i = st.top := by
    simp only [BvarImg.put, BvarImg.slot, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (show i < b.slots.length by omega), Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt htop
  have hne : ∀ j, j ≠ i → (b.put i st.top).slot j = b.slot j := by
    intro j hj
    simp only [BvarImg.put, BvarImg.slot, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
  refine ⟨by simp only [BvarImg.put, List.length_set, hlen], fun j hj hsj => ?_, fun g j hg => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [hself, ConLecheX86.Link.addNode_node_top]
    · rw [hne j hji] at hsj ⊢
      exact hX.node? (hb.sound j hj hsj)
  · rw [ConLecheX86.Link.addNode_node?] at hg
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
