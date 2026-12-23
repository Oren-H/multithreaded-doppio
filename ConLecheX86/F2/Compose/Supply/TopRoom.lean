import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F10.HoistSpecC16
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Supply.TopRoom

/-! ## Runs of units -/

def Run32 (a : BitVec 64) (n : Nat) : SepProp :=
  ∃∗ ws : List (BitVec 32), ⌜ws.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a ws

/-- A run of known units is a `Run32` of their count. -/
theorem run32_of_words (a : BitVec 64) (ws : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a ws ⊢ Run32 a ws.length :=
  entails_trans (pure_intro (φ := ws.length = ws.length) rfl)
    (sepExists_intro (P := fun w : List (BitVec 32) => ⌜w.length = ws.length⌝ ∗ X86WP.Heap.pointsToWords32 a w) ws)

/-- Two pure facts in front of two conjuncts, collected in front of their product. -/
theorem pure_pure_shuffle (φ ψ : Prop) (A B : SepProp) :
    ((⌜φ⌝ ∗ A) ∗ (⌜ψ⌝ ∗ B)) = (⌜φ⌝ ∗ (⌜ψ⌝ ∗ (A ∗ B))) := by
  rw [sepConj_assoc, sepConj_pure_left_comm]

/-- **Two adjacent runs are one run**: the second starts `4 * m` bytes after the first. -/
theorem run32_append (a : BitVec 64) (m n : Nat) :
    (Run32 a m ∗ Run32 (a + BitVec.ofNat 64 (4 * m)) n) ⊢ Run32 a (m + n) := by
  simp only [Run32, sepExists_sepConj]
  refine sepExists_elim fun ws1 => ?_
  simp only [sepConj_sepExists]
  refine sepExists_elim fun ws2 => ?_
  rw [pure_pure_shuffle]
  refine pure_elim fun h1 => pure_elim fun h2 => ?_
  rw [← h1, ← X86WP.Heap.WordList.words32_append]
  exact entails_trans
    (pure_intro (show (ws1 ++ ws2).length = ws1.length + n by simp [h2]))
    (sepExists_intro
      (P := fun w : List (BitVec 32) => ⌜w.length = ws1.length + n⌝ ∗ X86WP.Heap.pointsToWords32 a w)
      (ws1 ++ ws2))

/-- `run32_append` with the second base given by an equation. -/
theorem run32_append' (a b : BitVec 64) (m n : Nat) (hb : a + BitVec.ofNat 64 (4 * m) = b) :
    (Run32 a m ∗ Run32 b n) ⊢ Run32 a (m + n) := by
  subst hb; exact run32_append a m n

/-- Two byte offsets added at one base. -/
theorem addr_step (a : BitVec 64) (p q r : Nat) (h : p + q = r) :
    a + BitVec.ofNat 64 p + BitVec.ofNat 64 q = a + BitVec.ofNat 64 r := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h]

/-! ## The byte step -/

/-- Every 4-byte list is the little-endian bytes of one 32-bit unit (the 32-bit case of the heap layer's
`bytesW_W64_surj`, by the same proof). -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- **A run of bytes whose count is a multiple of four is a run of units.** The units come from
`bytesW_W32_surj`; nothing is said about the contents, the room's witness being existential. -/
theorem run32_of_bytes (n : Nat) : ∀ (a : BitVec 64) (bs : List (BitVec 8)), bs.length = 4 * n →
    (a ↦ₛ bs) ⊢ Run32 a n := by
  induction n with
  | zero =>
    intro a bs hl
    have hb : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hb
    rw [pointsToBytes_nil, ← X86WP.Heap.pointsToWords32_nil a]
    exact run32_of_words a []
  | succ k ih =>
    intro a bs hl
    have hlt : (bs.take 4).length = 4 := by rw [List.length_take]; omega
    have hld : (bs.drop 4).length = 4 * k := by rw [List.length_drop]; omega
    obtain ⟨w, hw⟩ := bytesW_W32_surj (bs.take 4) hlt
    have hu : unpack32 w = bs.take 4 := by rw [← hw, bytesW_W32]; rfl
    have haddr : (4#64 : BitVec 64) = BitVec.ofNat 64 (bs.take 4).length := by rw [hlt]
    have hstep : (a ↦ₛ bs) = (X86WP.Heap.pointsToWords32 a [w] ∗ ((a + 4#64) ↦ₛ bs.drop 4)) := by
      rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp,
        pointsTo32_eq_pointsToBytes, hu, haddr, ← pointsToBytes_append, List.take_append_drop]
    rw [hstep]
    refine entails_trans
      (sepConj_mono (run32_of_words a [w]) (ih (a + 4#64) (bs.drop 4) hld)) ?_
    have hr := run32_append a 1 k
    rw [Nat.add_comm 1 k] at hr
    simpa using hr

/-- **Four adjacent runs as one**, in the shapes the post holds them: three runs of 32-bit cells and one run of
bytes, at consecutive bases. Generic in the base and in the four lengths. -/
theorem run32_of_four (a : BitVec 64) (v1 v2 v3 : List (BitVec 32)) (bs : List (BitVec 8))
    (nb : Nat) (hb : bs.length = 4 * nb) :
    (X86WP.Heap.pointsToWords32 a v1 ∗
      (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * v1.length)) v2 ∗
        (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * v1.length + 4 * v2.length)) v3 ∗
          ((a + BitVec.ofNat 64 (4 * v1.length + 4 * v2.length + 4 * v3.length)) ↦ₛ bs)))) ⊢
      Run32 a (v1.length + (v2.length + (v3.length + nb))) := by
  refine entails_trans (sepConj_mono (run32_of_words a v1)
    (sepConj_mono (run32_of_words _ v2)
      (sepConj_mono (run32_of_words _ v3) (run32_of_bytes nb _ bs hb)))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right
    (run32_append' _ _ v3.length nb (addr_step a _ _ _ (by omega))))) ?_
  refine entails_trans (sepConj_mono_right
    (run32_append' _ _ v2.length _ (addr_step a _ _ _ (by omega)))) ?_
  exact run32_append' a _ v1.length _ rfl

/-! ## The room -/

theorem topRoom_eq_run (M : LMap) (S B : BitVec 64) :
    ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B =
      Run32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) (M.arenaWords - M.arenaLimit) :=
  rfl

/-- **Four adjacent runs at the arena's top end ARE the top room**: `run32_of_four` with the base and the unit count
read as `topRoom`'s. The four lengths' sum is the caller's `hsum`. -/
theorem topRoom_of_runs (M : LMap) (S B : BitVec 64) (v1 v2 v3 : List (BitVec 32)) (bs : List (BitVec 8))
    (nb : Nat) (hb : bs.length = 4 * nb)
    (hsum : v1.length + (v2.length + (v3.length + nb)) = M.arenaWords - M.arenaLimit) :
    (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) v1 ∗
        (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit) + BitVec.ofNat 64 (4 * v1.length)) v2 ∗
          (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit) +
              BitVec.ofNat 64 (4 * v1.length + 4 * v2.length)) v3 ∗
            ((B + BitVec.ofNat 64 (4 * M.arenaLimit) +
              BitVec.ofNat 64 (4 * v1.length + 4 * v2.length + 4 * v3.length)) ↦ₛ bs)))) ⊢
      ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B := by
  rw [topRoom_eq_run, ← hsum]
  exact run32_of_four (B + BitVec.ofNat 64 (4 * M.arenaLimit)) v1 v2 v3 bs nb hb

theorem topRoom_of_kept (M : LMap) (S B : BitVec 64)
    (ids : ConLecheX86.Prove.F1.Apply.IdImg) (hi : ConLecheX86.Prove.F10.HoistC16.HImg)
    (hnm : ids.nm.base = B + BitVec.ofNat 64 (4 * M.arenaLimit))
    (hlv : ids.lv.base = ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length))
    (hex : ids.ex.base =
      ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length + 4 * ids.lv.cells.length))
    (hhb : hi.hb = ids.nm.base +
      BitVec.ofNat 64 (4 * ids.nm.cells.length + 4 * ids.lv.cells.length + 4 * ids.ex.cells.length))
    (nb : Nat) (hb : hi.area.length = 4 * nb)
    (hsum : ids.nm.cells.length + (ids.lv.cells.length + (ids.ex.cells.length + nb)) =
      M.arenaWords - M.arenaLimit) :
    (X86WP.Heap.pointsToWords32 ids.nm.base ids.nm.cells ∗ (X86WP.Heap.pointsToWords32 ids.lv.base ids.lv.cells ∗
        (X86WP.Heap.pointsToWords32 ids.ex.base ids.ex.cells ∗ (hi.hb ↦ₛ hi.area)))) ⊢
      ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B := by
  rw [hlv, hex, hhb, hnm]
  exact topRoom_of_runs M S B ids.nm.cells ids.lv.cells ids.ex.cells hi.area nb hb hsum

/-- **At a map whose arena has no top end the room is empty**: `arenaWords = arenaLimit` makes `topRoom`'s run zero
units long, and `emp` gives it (the full map's arm). -/
theorem topRoom_of_emp (M : LMap) (S B : BitVec 64) (h : M.arenaWords = M.arenaLimit) :
    (emp : SepProp) ⊢ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B := by
  rw [topRoom_eq_run, h, Nat.sub_self, ← X86WP.Heap.pointsToWords32_nil (B + BitVec.ofNat 64 (4 * M.arenaLimit))]
  exact run32_of_words _ []

end ConLecheX86.F2.Compose.Supply.TopRoom
