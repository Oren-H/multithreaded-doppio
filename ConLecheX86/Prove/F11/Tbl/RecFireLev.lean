import ConLecheX86.Prove.F11.Tbl.RecFireCuts
import X86WP.Heap.Words
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.Prove.F11.Tbl.RecFireCode (code)

theorem lev_ib_snoc (fr : BitVec 64) (l : List Handle) (j : Nat) (hj : j < l.length) :
    IbList (fr + 8#64) (u32s (l.take (j + 1))) =
      IbList (fr + 8#64) (u32s (l.take j)) ∗ ((fr + 8#64 + BitVec.ofNat 64 (4 * j)) ↦₃₂ BitVec.ofNat 32 l[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, u32s, List.map_append, List.map_cons, List.map_nil, IbList]
  rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp,
    List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]

/-- A u32 list with one cell more. -/
theorem lev_ib_app1 (p : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    IbList p (vs ++ [v]) = IbList p vs ∗ ((p + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  simp only [IbList]
  rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]

/-- `andq $4` on a 4-aligned word: the word mod 8. -/
theorem lev_and4 (p : BitVec 64) (h4 : p.toNat % 4 = 0) : (p &&& 4#64).toNat = p.toNat % 8 := by
  rw [BitVec.toNat_and]
  have hm : (4#64).toNat = (2 ^ 1 - 1) <<< 2 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  omega

/-- The first four bytes of an owned region. -/
theorem lev_split4 (r : BitVec 64) (n : Nat) (h : 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion r n = memRegion r 4 ∗ memRegion (r + 4#64) (n - 4) := by
  have := memRegion_split r 4 (n - 4) (by omega)
  rw [show 4 + (n - 4) = n by omega] at this
  exact this

theorem lev_sub_add4 {x B : BitVec 64} {off : Nat} (h : (x - B).toNat = off) (ho : off + 4 < 2 ^ 64) :
    (x + 4#64 - B).toNat = off + 4 := by
  rw [BitVec.toNat_sub] at h ⊢
  rw [BitVec.toNat_add]
  have := x.isLt; have := B.isLt
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

variable [XHost] (T : TierI)

omit [XHost] in
/-- The room with its top word at an address given by another term (`r14` at a read). -/
theorem lev_room_at {S S' b top lim : BitVec 64} (h : S' = S) :
    IbRoom S b top lim = ((S + 936#64) ↦₆₄ b) ∗ ((S' + 944#64) ↦₆₄ top) ∗ ((S + 952#64) ↦₆₄ lim) ∗
      memRegion top (lim.toNat - top.toNat) := by
  subst h; rfl

omit [XHost] in
theorem lev_sat_pure_in4 {φ : Prop} {A B C D E G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E)) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ (D ∗ E) ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem lev_wpS_pure_in4 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D E' G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := lev_sat_pure_in4 hm; h hφ m hm'

omit [XHost] in
/-- The `round8 n` bytes `ib_alloc` hands back: the first `n` and the pad. -/
theorem lev_split_r8 (r : BitVec 64) (n : Nat) (hn : n + 8 ≤ 2 ^ 64) :
    memRegion r (round8 n) = memRegion r n ∗ memRegion (r + BitVec.ofNat 64 n) (round8 n - n) := by
  have h := memRegion_split r n (round8 n - n) (by unfold round8; omega)
  rw [show n + (round8 n - n) = round8 n by unfold round8; omega] at h
  exact h

omit [XHost] in
theorem lev_sw32 (n : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

omit [XHost] in
theorem lev_le_r8 (n : Nat) : n ≤ round8 n := by unfold round8; omega

end ConLecheX86.Prove.F11.Tbl.RecFire
