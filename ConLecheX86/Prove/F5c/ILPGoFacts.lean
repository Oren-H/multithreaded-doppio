import ConLecheX86.Prove.F5c.ILPGoCuts
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell cacheWords)

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c

/-! ## Store steps -/

/-! Helpers of this file (sub-namespace `Facts`). -/
namespace Facts

/-- `Grow` composes. -/
theorem grow_comp {a b c : StoreImg} (h1 : Grow a b) (h2 : Grow b c) : Grow a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

/-- A node's cache words lie inside its footprint. -/
theorem cacheWords_lt : ∀ (v : Node) (w : Nat), w ∈ cacheWords v → w < v.words
  | .e (.bvar _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.fvar _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.sort _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.const _ _), w, hw => by have h : w ∈ [2, 3] := hw; show w < 4; simp at h; omega
  | .e (.app _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.lam _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.forallE _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.letE _ _ _), w, hw => by have h : w ∈ [2] := hw; show w < 4; simp at h; omega
  | .e (.natLit v), w, hw => by
    have h : w ∈ [2] := hw
    show w < (if v < 2 ^ 64 then 3 else 5 + limbs v)
    simp at h; split <;> omega
  | .e (.strLit _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.proj _ _ _), w, hw => by have h : w ∈ [2] := hw; show w < 4; simp at h; omega
  | .l .zero, w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.succ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.max _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.imax _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.param _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .ls _, w, hw => by have h : w ∈ ([] : List Nat) := hw; simp at h
  | .n .anonymous, w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .n (.str _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .n (.num _ _), w, hw => by have h : w ∈ [2] := hw; show w < 4; simp at h; omega
  | .s _, w, hw => by have h : w ∈ ([] : List Nat) := hw; simp at h

end Facts

open Facts

theorem StoreStep.trans {a b c : Store} {ia ib ic : StoreImg} (h1 : StoreStep a b ia ib) (hok : StoreImgOK b ib)
    (hx : Ext b c) (h2 : StoreStep b c ib ic) (hxab : Ext a b) : StoreStep a c ia ic := by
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
    have hspan : g + ent'.node.words ≤ b.top := (hok.wf.span g ent' hb).2
    have hwl : w < ent'.node.words := cacheWords_lt ent'.node w hw
    have hlt : g + w < ib.top := by
      rw [hok.top]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hwl g) hspan
    have hold := g2.old (g + w) hlt
    exact hold.trans (f1 g ent' hb ha w hw)

/-! ## The lists and the memo on a grown store -/

namespace Facts

end Facts

namespace Facts

end Facts

/-! ## Ghost states -/

/-- The callee's ghost value at a recursive call from the ghost state `ls`. -/
def LPArgs.at {V : Tables} (x : LPArgs V) (ls : LS V) : LPArgs V :=
  { x with st := ls.st, img := ls.img, vi := ls.vi, ws := ls.ws }

/-! ## The stack area -/

/-- The stack area below `r` as a room of `r - lo` bytes (the form of `wpS_callR`'s room). -/
theorem stackCells_room (lo r : BitVec 64) (h : lo.toNat ≤ r.toNat) :
    StackCells lo r = memRegion (r - BitVec.ofNat 64 (r.toNat - lo.toNat)) (r.toNat - lo.toNat) := by
  show memRegion lo (r.toNat - lo.toNat) = _
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  have := lo.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The return slot of a call from the top of the area. -/
theorem stackCells_split {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    StackCells lo r = memRegion (r - 8#64) 8 ∗ StackCells lo (r - 8#64) := by
  show memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat)
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [memRegion_split_below (n := 8) h, e]

/-- The area from `lo` to `r` is the area to `r - n` and the `n` bytes below `r`. -/
theorem stackCells_below {lo r : BitVec 64} {n : Nat} (h : lo.toNat + n ≤ r.toNat) :
    StackCells lo r = StackCells lo (r - BitVec.ofNat 64 n) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  show memRegion lo (r.toNat - lo.toNat) =
    memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n
  have e : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [memRegion_split_below h, sepConj_comm, e]

end ConLecheX86.Prove.F5c.ILPGo
