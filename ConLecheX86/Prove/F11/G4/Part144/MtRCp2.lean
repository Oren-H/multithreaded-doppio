import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part144.MtRO
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.Leaf.StructDomsModel
import ConLecheX86.Prove.F11.G4.Part144.MtRCp2233Give

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-! ## The model's lists -/

omit [XHost] in
/-- The recursive fields among the first `n` are at most `n`. -/
theorem cp2_recsUpto_length_le (x : ClassCtor) (n : Nat) : (recsUpto x n).length ≤ n := by
  have h : (recsUpto x n).length ≤ (List.range n).length := by
    unfold recsUpto
    first
      | exact List.length_filterMap_le ..
      | exact List.length_filterMap_le _ _
      | exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_refl _)
  rw [List.length_range] at h
  exact h

omit [XHost] in
/-- A cell written at the end of a list: the list with that cell in place of the junk one. -/
theorem cp2_set_snoc {α : Type} : ∀ (xs : List α) (v w : α), (xs ++ [v]).set xs.length w = xs ++ [w]
  | [], _, _ => rfl
  | x :: xs, v, w => by
    show x :: ((xs ++ [v]).set xs.length w) = x :: (xs ++ [w])
    rw [cp2_set_snoc xs v w]

omit [XHost] in
theorem cp2_set_snoc' {α : Type} (xs : List α) (v w : α) (n : Nat) (hn : xs.length = n) :
    (xs ++ [v]).set n w = xs ++ [w] := by
  subst hn; exact cp2_set_snoc xs v w

omit [XHost] in
theorem cp2_u32s_take_succ (ihs : List Handle) (j : Nat) (hj : j < ihs.length) :
    u32s (List.take (j + 1) ihs) = u32s (List.take j ihs) ++ [BitVec.ofNat 32 ihs[j]] := by
  rw [List.take_succ_eq_append_getElem hj]
  simp only [u32s, List.map_append, List.map_cons, List.map_nil]

omit [XHost] in
/-- The cell of the ihs array the machine reads at `j`. -/
theorem cp2_u32s_getD (ihs : List Handle) (j : Nat) (hj : j < ihs.length) :
    (u32s ihs).getD j 0#32 = BitVec.ofNat 32 ihs[j] := by
  rw [List.getD_eq_getElem?_getD, show u32s ihs = ihs.map (BitVec.ofNat 32) from rfl,
    List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-! ## The room's bytes as cells -/

/-- Every 4-byte list is the little-endian bytes of one 32-bit word (the `.W64` form is the rule library's
`bytesW_W64_surj`). -/
theorem cp2_bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- **Four owned bytes are one 32-bit cell** (the rule library's `memRegion_eight`, for `.W32`). -/
theorem cp2_memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := cp2_bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-! ## The `all` array, split at the binders -/

/-- **The `all` array split after the `n` binders**: the two halves, the second at `%r8`. -/
theorem cp2_all_split (L : BitVec 64) (bs ys : List Handle) (n : Nat) (Z : SepProp)
    (h : bs.length = n) :
    (IbList L (u32s (bs ++ ys)) ∗ Z)
      = (IbList L (u32s bs) ∗ (IbList (L + BitVec.ofNat 64 (4 * n)) (u32s ys) ∗ Z)) := by
  have e : IbList L (u32s (bs ++ ys))
      = (IbList L (u32s bs) ∗ IbList (L + BitVec.ofNat 64 (4 * n)) (u32s ys)) := by
    show X86WP.Heap.pointsToWords32 L (u32s (bs ++ ys)) = _
    rw [show u32s (bs ++ ys) = u32s bs ++ u32s ys from by
        simp only [u32s, List.map_append],
      X86WP.Heap.WordList.words32_append, List.length_map, h]
  rw [e, sepConj_assoc]

/-- **The junk cell above a written prefix joined to it**: one list, one cell longer. -/
theorem cp2_snoc' (L : BitVec 64) (xs : List (BitVec 32)) (v : BitVec 32) (n : Nat) (Z : SepProp)
    (hn : xs.length = n) :
    (IbList L xs ∗ (((L + BitVec.ofNat 64 (4 * n)) ↦₃₂ v) ∗ Z)) = (IbList L (xs ++ [v]) ∗ Z) := by
  have e : IbList L (xs ++ [v]) = (IbList L xs ∗ ((L + BitVec.ofNat 64 (4 * n)) ↦₃₂ v)) := by
    show X86WP.Heap.pointsToWords32 L (xs ++ [v]) = _
    rw [X86WP.Heap.WordList.words32_append, hn,
      X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
  rw [e, sepConj_assoc]

omit [XHost] in
/-- The u32 cells of handles below `2 ^ 32` read back as the handles (`MtREntry`'s `hmapid`). -/
theorem cp2_mapid : ∀ l : List Handle, (∀ f ∈ l, f < 2 ^ 32) →
    List.map BitVec.toNat (u32s l) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons f fs ih =>
    intro hl
    have h1 : (BitVec.ofNat 32 f).toNat = f := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hl f (List.mem_cons_self ..))
    simp only [u32s, List.map_cons, h1, ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))]

/-- A give-up's memory: everything but the caller's own frame absorbed (`MtRConcl`'s `end_any_mtC`). -/
theorem cp2_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The room's first record -/

/-! ## The region -/

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
