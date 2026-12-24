import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.Link2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (logOf logOf_range getD_replicate' hotLimit hotLimit_lt hot0 hot0_slot hot0_occ bv0 bv0_slot at' at'_toNat lgApp lgLam lgPi lgGen)

namespace ConLecheX86.F2.Prove.F0.Layout

/-- The empty store of the second form has no node. -/
theorem node?_empty (cap : Nat) (h : Handle) : (Store.empty2 cap).node? h = none := by
  have hn : (Store.empty2 cap).nodes = ∅ := rfl
  unfold Store.node?
  rw [hn, Std.HashMap.getElem?_empty]
  rfl

theorem nodes_empty (cap : Nat) (h : Handle) : (Store.empty2 cap).nodes[h]? = none := by
  have hn : (Store.empty2 cap).nodes = ∅ := rfl
  rw [hn, Std.HashMap.getElem?_empty]

/-- An empty hot table stands for the empty store (second form). -/
theorem hot0_ok (keyOf : Node → Option (BitVec 64)) (cap : Nat) (base : BitVec 64) (lg : Nat)
    (h2 : 2 ≤ lg) (h56 : lg ≤ 56) {near : Nat} : HotOK keyOf (Store.empty2 cap) (hot0 base lg near) where
  lg_pos := show 1 ≤ lg by omega
  lg_le := h56
  len := by simp only [hot0, HotImg.n, List.length_replicate]
  count := (hot0_occ base lg).symm
  limit := Nat.zero_le _
  limit_lt := hotLimit_lt lg h2
  sound := fun i _ hs => absurd (hot0_slot base lg i) hs
  complete := fun h _ _ hv _ => by rw [node?_empty] at hv; cases hv

/-- The empty T_GEN image at `base` with `2^lg` slots. -/
theorem genE_slot (base : BitVec 64) (lg f i : Nat) :
    GenImg.slot ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0, f⟩ i = 0#64 := by
  simp only [GenImg.slot, getD_replicate']
  split <;> rfl

theorem genE_occ (base : BitVec 64) (lg f : Nat) :
    GenImg.occ ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0, f⟩ = 0 := by
  unfold GenImg.occ
  rw [List.filter_eq_nil_iff.mpr (fun i _ => by rw [genE_slot]; decide)]
  rfl

theorem genE_ok (cap : Nat) (base : BitVec 64) (lg : Nat) (h2 : 2 ≤ lg) (h31 : lg ≤ 31) (h3 : 3 ≤ lg)
    (hal : base.toNat % 8 = 0) (hw : base.toNat + 8 * 2 ^ lg ≤ 2 ^ 64) (f : Nat) (hf3 : 3 ≤ f) (hf : f ≤ lg) :
    GenOKx (Store.empty2 cap) ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0, f⟩ where
  lg_pos := show 1 ≤ lg by omega
  lg_le31 := h31
  len := by simp only [GenImg.n, List.length_replicate]
  count := (genE_occ base lg f).symm
  limit := Nat.zero_le _
  limit_lt := hotLimit_lt lg h2
  sound := fun i _ hs => absurd (genE_slot base lg f i) hs
  complete := fun h _ hv _ => by rw [node?_empty] at hv; cases hv
  lg_ge3 := h3
  al8 := hal
  nowrap := hw
  flg_ge3 := hf3
  flg_le := hf

variable [XHost]

end ConLecheX86.F2.Prove.F0.Layout
