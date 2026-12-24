import ConLecheX86.F2.Store.Acc2

open Kraken.X64

open ConLecheX86.Model X86WP

namespace ConLecheX86.Prove.Store

/-- **The bytes of a node that are no key**, by its kind (offset, length): the blocks of `NodeWr`. -/
def keptOf : Node → List (Nat × Nat)
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) => [(1, 1)]
  | .e (.const ..) => [(1, 1), (16, 16)]
  | .e _ => [(1, 1), (16, 8)]
  | .l _ => [(16, 4)]
  | .n _ => [(16, 4)]
  | _ => []

/-- `x` is such a byte of a node of the store `old` in the arena at `B`. -/
def KeptByte (B : BitVec 64) (old : Store) (x : BitVec 64) : Prop :=
  ∃ (h : Nat) (v : Node), old.node? h = some v ∧ ∃ r ∈ keptOf v, ∃ j, j < r.2 ∧ x = B + BitVec.ofNat 64 (4 * h + r.1 + j)

/-- They lie inside the node. -/
theorem keptOf_units [XHost] (v : Node) : ∀ r ∈ keptOf v, r.1 + r.2 ≤ 4 * v.units := by
  have hu := units_long v
  cases v with
  | e x => cases x <;> (simp only at hu; intro r hr; simp only [keptOf, List.mem_cons, List.not_mem_nil, or_false] at hr; first | (rcases hr with rfl | rfl <;> dsimp only <;> omega) | (subst hr; dsimp only; omega))
  | l x => simp only at hu; intro r hr; simp only [keptOf, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega
  | n x => simp only at hu; intro r hr; simp only [keptOf, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega
  | _ => intro r hr; cases hr

/-- **Where all of them may be written, `NodeWr` holds.** -/
theorem nodeWr_of [XHost] {B : BitVec 64} {h : Nat} {v : Node} (hw : ∀ r ∈ keptOf v, WrOK (B + BitVec.ofNat 64 (4 * h + r.1)) r.2) : NodeWr B h v := by
  cases v with
  | e x => cases x <;> first | exact hw (1, 1) (by simp [keptOf]) | exact ⟨hw (1, 1) (by simp [keptOf]), hw (16, _) (by simp [keptOf])⟩
  | l x => exact hw (16, 4) (by simp [keptOf])
  | n x => exact hw (16, 4) (by simp [keptOf])
  | _ => trivial

structure Retie (st : Store) (img : StoreImg2) (fl : Nat) (old : Store) : Prop where
  floor : fl ≤ img.top
  tie : ∀ (h : Handle) (v : Node), st.node? h = some v → h < fl → old.node? h = some v
  inside : ∀ (h : Nat) (v : Node), old.node? h = some v → h + v.units ≤ img.us.length

theorem Retie.none (st : Store) (img : StoreImg2) : Retie st img 0 (Store.empty 0) :=
  ⟨Nat.zero_le _, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun h v hv => by simp [Store.node?, Store.empty] at hv⟩

theorem Retie.self {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : Retie st img img.top st where
  floor := Nat.le_refl _
  tie := fun _ _ hv _ => hv
  inside := fun h v hv => by
    obtain ⟨ent, he, rfl⟩ := node?_eq_some hv
    rw [hok.arena.len]
    exact Nat.le_trans (hok.wf2.span h ent he).2 hok.wf2.top_le

theorem StoreImgOK2.retie {st : Store} {img : StoreImg2} {fl : Nat} {old : Store} (h : StoreImgOK2 st img) (hr : Retie st img fl old) : StoreImgOK2 st { img with fl := fl, old := old } :=
  ⟨h.wf2, h.arena, h.top, h.limit, h.tapp, h.tlam, h.tpi, h.behind, hr.floor, hr.tie⟩

end ConLecheX86.Prove.Store
