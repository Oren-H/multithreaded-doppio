import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Compose.Bridge.LeafReadersB
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.WalkPure

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw)
open ConLecheX86.Compose.Bridge.RfvK (keptOf keptOf_wb keptOf_gen keptOf_walk walkCells_noRO)

namespace ConLecheX86.Compose.Bridge.MentAnyK

variable [XHost]

/-! ## Step 1: the lend -/

omit [XHost] in
theorem post_drop2 {φ : Prop} {A B C D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D) ⊢ (⌜φ⌝ ∗ (A ∗ C ∗ D)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [show (A ∗ B ∗ C ∗ D) = ((A ∗ C ∗ D) ∗ B) by ac_rfl]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-! ## Step 3: the knot form -/

omit [XHost] in
theorem names_u32s {hs : List Handle} (h : ∀ x ∈ hs, x < 2 ^ 32) : names (u32s hs) = hs := by
  unfold names u32s
  rw [List.map_map]
  conv => rhs; rw [← List.map_id hs]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h a ha)

omit [XHost] in
theorem bw_toNat (b : Bool) : (bw b).toNat = b.toNat := by
  cases b <;> rfl

end ConLecheX86.Compose.Bridge.MentAnyK
