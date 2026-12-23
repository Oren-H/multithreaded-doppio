import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.LeafMakersA

/-! ## The facts the two lifts need besides the machine part -/

theorem intern_at {I : IndCtx RState} (hst : ∀ s, I.store s = s.store)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : Node} {h : Handle} {st' : Store}
    (hm : σ.store.intern v = some (h, st')) :
    (@intern RState I v) σ = .ok (h, { σ with store := st' }) := by
  simp only [intern, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, hst, hset, Pure.pure, StateT.pure, Except.pure, Except.bind]
  rw [hm]
  rfl

/-- A live level handle lies below `2 ^ 32` (the machine moves it with `movl`). -/
theorem liveL_lt32 {st : Store} {u : Handle} (hwf : st.WF) (hl : Leaf.LiveL st u) : u < 2 ^ 32 := by
  unfold Leaf.LiveL Store.viewL? at hl
  split at hl
  · exact (handle_bounds hwf ‹_›).2
  · simp at hl

/-- A live level handle decodes (under `WF`). -/
theorem liveL_decodes {st : Store} {u : Handle} (hwf : st.WF) (hl : Leaf.LiveL st u) :
    (st.decodeL u).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv

/-- The handles of a W_IB list read back as numbers, when each of them fits in 32 bits. -/
theorem u32s_toNat (us : List Handle) (hb : ∀ u ∈ us, u < 2 ^ 32) :
    (Leaf.u32s us).map (·.toNat) = us := by
  induction us with
  | nil => rfl
  | cons a l ih =>
    have ha : a < 2 ^ 32 := hb a (by simp)
    have hl : ∀ u ∈ l, u < 2 ^ 32 := fun u hu => hb u (by simp [hu])
    show ((BitVec.ofNat 32 a) :: Leaf.u32s l).map (·.toNat) = a :: l
    rw [List.map_cons, ih hl]
    congr 1
    show (BitVec.ofNat 32 a).toNat = a
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ha

theorem ibList_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    IbList a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil]
    exact X86WP.Heap.pointsToWords32_nil a
  | cons v vs ih =>
    have ih' : X86WP.Heap.pointsToWords32 (a + 4#64) vs
        = ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) vs := ih (a + 4#64)
    show X86WP.Heap.pointsToWords32 a (v :: vs) = ConLecheX86.Prove.Store.pointsToWords32 a (v :: vs)
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih']

/-- A live expression handle decodes (under `WF`). -/
theorem liveE_decodes {st : Store} {u : Handle} (hwf : st.WF) (hl : LiveE st u) :
    (st.decodeE u).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

theorem liveLs_of_intern {st st' : Store} {us : List Handle} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.intern (.ls us) = some (h, st')) : Leaf.LiveLs st' h := by
  have hview : st'.viewLs? h = some us := by
    simp only [Store.viewLs?, node?_of_intern hwf hi]
  exact ConLecheX86.Link.decodeLs_isSome_of_view hwf' hview

variable [XHost]

end ConLecheX86.Compose.Bridge.LeafMakersA
