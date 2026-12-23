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
open ConLecheX86.Prove.F11.MentionsGo (mentAnyC MAArgs EntryAfter EntryOK mentKind names bw)
open ConLecheX86.Compose.Bridge.RfvK (walkW kept_split keptOf keptOK_walk kept_walkLen kept_stamps
  keptOf_wb keptOf_gen keptOf_walk walkCells_noRO)

namespace ConLecheX86.Compose.Bridge.MentAnyK

variable [XHost]

/-! ## Step 1: the lend -/

/-- What the caller owns of the native's cells: the names. -/
def ownM (x : MAArgs) (t : MachineData) : SepProp := IbList t.regs.rdi.toBitVec x.as

/-- What the caller passes besides: the arena words, the walk words, the stack area. -/
def qM (x : MAArgs) (t : MachineData) : SepProp :=
  (t.regs.r15.toBitVec ↦₆₄* x.w.ws) ∗ ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase x.w.mws ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)

/-- What the caller keeps of the post: the native's, without the names. -/
def qM' (x : MAArgs) (t _s : MachineData) : SepProp :=
  ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64), ⌜EntryAfter mentKind x.w gen' mws'⌝ ∗
    ((t.regs.r15.toBitVec ↦₆₄* x.w.ws) ∗ ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.w.lim gen' x.w.wbase mws' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))

omit [XHost] in
theorem post_drop2 {φ : Prop} {A B C D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D) ⊢ (⌜φ⌝ ∗ (A ∗ C ∗ D)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [show (A ∗ B ∗ C ∗ D) = ((A ∗ C ∗ D) ∗ B) by ac_rfl]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-- **The lent contract**: `mentAnyC` with the names owned by the caller. -/
theorem lent_meets {d : Nat} {e : Int64} (h : mentAnyC.Meets d e) :
    (lendC mentAnyC ownM qM qM').Meets d e :=
  meets_lend h ownM (fun x t => t.regs.rdi.toBitVec ↦₃₂ᵣ* x.as) qM qM'
    (fun _ _ => ConLecheX86.Prove.F11.lends_words32 _ _)
    (fun x t => by
      simp only [mentAnyC, qM]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl))
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post_drop2)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
        (SepProp.NoRO.sepConj (walkCells_noRO _ _ _ _ _) (SepProp.NoRO.memRegion _ _))))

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
