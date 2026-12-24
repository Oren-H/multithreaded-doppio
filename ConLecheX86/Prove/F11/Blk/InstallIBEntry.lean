import ConLecheX86.Prove.F11.Blk.InstallIBMeas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-! ## Helpers -/

section Helpers

variable [XHost]

omit [XHost] in
theorem round8_self {m : Nat} (h : m % 8 = 0) : round8 m = m := by unfold round8; lia

omit [XHost] in
/-- The stack area of the entry `[lo, r)` is the nine words of the frame (the five slots and the four saved
words) beside the area below it. -/
theorem frame72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 72#64) 40 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 72#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have e72 : (r - 72#64).toNat = r.toNat - 72 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s1 := memRegion_split (r - 72#64) 40 32 (by lia)
  have s2 := memRegion_split (r - 32#64) 8 24 (by lia)
  have s3 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s4 := memRegion_split (r - 16#64) 8 8 (by lia)
  have a1 : r - 72#64 + BitVec.ofNat 64 40 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4
  rw [memRegion_split_below (n := 72) h, e72]
  show memRegion (r - 72#64) 72 ∗ _ = _
  rw [s1, s2, s3, s4]
  simp only [sepConj_assoc]

omit [XHost] in
/-- The slot area's five words, each as a cell of its own: `[rsp]` (the `ib_is_rec` answer), `[rsp+8]` (the DL
block), and the three the entry leaves untouched (the cut's `c0`, `c1`, `c2`). -/
theorem slots40 (a : BitVec 64) :
    memRegion a 40 = ∃∗ c4 : BitVec 64, ∃∗ c3 : BitVec 64, ∃∗ c2 : BitVec 64, ∃∗ c1 : BitVec 64,
      ∃∗ c0 : BitVec 64,
      ((a ↦₆₄ c0) ∗ (((a + 8#64) ↦₆₄ c1) ∗ (((a + 16#64) ↦₆₄ c2) ∗
        (((a + 24#64) ↦₆₄ c3) ∗ ((a + 32#64) ↦₆₄ c4))))) := by
  have s1 := memRegion_split a 8 32 (by lia)
  have s2 := memRegion_split (a + 8#64) 8 24 (by lia)
  have s3 := memRegion_split (a + 16#64) 8 16 (by lia)
  have s4 := memRegion_split (a + 24#64) 8 8 (by lia)
  have a1 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [a1] at s2; rw [a2] at s3; rw [a3] at s4
  rw [s1, s2, s3, s4, memRegion_eight a, memRegion_eight (a + 8#64), memRegion_eight (a + 16#64),
    memRegion_eight (a + 24#64), memRegion_eight (a + 32#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]

omit [XHost] in
/-- A word list owns its bytes. -/
theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    simp only [X86WP.Heap.pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons w ws ih =>
    rw [X86WP.Heap.pointsToWords64_cons, List.length_cons,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia, memRegion_split _ 8 _ (by simp at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by simp at h; lia))

omit [XHost] in
/-- **`8 k` owned bytes are a word list of length `k`** (the DL block `ib_alloc` hands back). -/
theorem region_words : ∀ (k : Nat) (a : BitVec 64), 8 * k ≤ 2 ^ 64 →
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  intro k
  induction k with
  | zero =>
    intro a _
    rw [Nat.mul_zero, memRegion_zero]
    refine Entails.sepExists_right (x := ([] : List (BitVec 64))) ?_
    rw [pointsToWords64_nil]
    exact pure_intro rfl
  | succ k ih =>
    intro a h
    rw [show 8 * (k + 1) = 8 + 8 * k by lia, memRegion_split a 8 (8 * k) (by lia), memRegion_eight]
    refine SepProp.entails_trans (sepConj_mono_right (ih (a + 8#64) (by lia))) ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (x := v :: ws) ?_
    rw [sepConj_pure_left_comm, pointsToWords64_cons]
    exact pure_elim fun hw => pure_intro (by simp [hw])

omit [XHost] in
theorem memRegion_words (k : Nat) (a : BitVec 64) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) = ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  refine SepProp.Entails.antisymm (region_words k a h) ?_
  refine Entails.sepExists_elim fun ws => pure_elim fun hw => ?_
  have e : 8 * k = 8 * ws.length := by rw [hw]
  rw [e]
  exact words64_region a ws (by lia)

omit [XHost] in
/-- A copy of a record of the chunks, the chunks staying whole (an equality, to be rewritten either way). -/
theorem ro_eq1 {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R = ROCells R ∗ (a ↦₆₄ᵣ* rec) :=
  SepProp.Entails.antisymm (ro_take h) (ro_give h)

/-- A record of the chunks is readable. -/
theorem roRd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (hacc : ROAcc R) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by lia)
    · exact ih ⟨c', hc', o, rfl, hl, hr⟩ hacc.2

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem wpS_sepEx {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
/-- A `movl 0(%r)` read models the low field as a shift by zero. -/
theorem shr0 (w : BitVec 64) : w >>> 0 = w := by simp

omit [XHost] in
/-- **The block `ib_alloc` hands back**: its first word (the count `[DL]`) and the `8 N` words above it. -/
theorem dlSplit (d : BitVec 64) (N : Nat) (h : 8 + 64 * N ≤ 2 ^ 64) :
    memRegion d (8 + 64 * N) = ∃∗ ws : List (BitVec 64), ∃∗ v : BitVec 64,
      ⌜ws.length = 8 * N⌝ ∗ ((d ↦₆₄ v) ∗ ((d + 8#64) ↦₆₄* ws)) := by
  rw [memRegion_split d 8 (64 * N) (by lia), memRegion_eight d,
    show 64 * N = 8 * (8 * N) by lia,
    memRegion_words (8 * N) (d + BitVec.ofNat 64 8) (by lia)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_pure_left_comm]

end Helpers

/-! ## The region of the entry -/

section Region

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

end Region

end ConLecheX86.Prove.F11.Blk.IIns
