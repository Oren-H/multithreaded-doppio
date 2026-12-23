import ConLecheX86.Prove.F11.DreadSpec
import ConLecheX86.Prove.F11.DreadSlotsModel

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel

/-! ## Cells and bytes -/

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- `4 k` owned bytes are `k` 32-bit cells. -/
theorem region_words32 (a : BitVec 64) (k : Nat) (hk : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a ws := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_trans (pure_intro (P := emp) (rfl : ([] : List (BitVec 32)).length = 0))
      (sepExists_intro (P := fun ws => ⌜ws.length = 0⌝ ∗ X86WP.Heap.pointsToWords32 a ws) [])
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega)]
    refine entails_trans (sepConj_mono (memRegion_four a) (ih (a + BitVec.ofNat 64 4) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws => ⌜ws.length = k + 1⌝ ∗
      X86WP.Heap.pointsToWords32 a ws) (v :: ws))
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    exact entails_refl _

/-- `k` 32-bit cells are `4 k` owned bytes. -/
theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; omega)]
    exact sepConj_mono (pts32_region a v) (ih (a + 4#64) (by simp at hk; omega))

/-- Two adjacent stretches of owned bytes are one. -/
theorem region_join (a : BitVec 64) (i j : Nat) (h : i + j ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j ⊢ memRegion a (i + j) := by
  rw [memRegion_split a i j h]; exact entails_refl _

/-- Two stretches, the second at an address `b` with `b = a + i`. -/
theorem region_join' {a b : BitVec 64} {i j : Nat} (hb : b.toNat = a.toNat + i) (h : a.toNat + i + j ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion b j ⊢ memRegion a (i + j) := by
  have e : b = a + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e]; exact region_join a i j (by omega)

/-- A 64-bit cell is eight owned bytes (the library's, named here). -/
theorem pts64_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := pointsTo64_memRegion a v

/-! ## The ih pairs and the payloads as bytes -/

theorem ihWords_length (ihs : List (Nat × Nat)) : (ihWords ihs).length = 2 * ihs.length := by
  induction ihs with
  | nil => rfl
  | cons q ihs ih => obtain ⟨f, t⟩ := q; simp only [ihWords, List.length_cons, ih]; omega

theorem payload_region (sl : ClassSlot) (P : BitVec 64) (h : P.toNat + payloadBytes sl ≤ 2 ^ 64) :
    payloadCells sl P ⊢ memRegion P (payloadBytes sl) := by
  cases sl with
  | motive k =>
    simp only [payloadCells, payloadBytes] at h ⊢
    have := words32_region P (u32s k.ds) (by simp only [List.length_map]; omega)
    simpa only [List.length_map] using this
  | minor c cn ihs =>
    simp only [payloadCells, payloadBytes, IhCells] at h ⊢
    have := words32_region P (ihWords ihs) (by rw [ihWords_length]; omega)
    rw [ihWords_length, show 4 * (2 * ihs.length) = 8 * ihs.length by omega] at this
    exact this

/-- A chunk is its bytes. -/
theorem chunk_region (sl : ClassSlot) (u w P : BitVec 64) :
    chunk sl u w P ⊢ ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat) := by
  unfold chunk
  refine pure_elim fun ⟨h1, h2, _⟩ => ?_
  have hw := w.isLt
  refine entails_trans ?_ (pure_intro (by omega))
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (payload_region sl P (by omega)))) ?_
  have e1 := region_join' (a := u) (b := P) (i := P.toNat - u.toNat) (j := payloadBytes sl) (by omega) (by omega)
  have e2 := region_join' (a := u) (b := P + BitVec.ofNat 64 (payloadBytes sl)) (i := P.toNat - u.toNat +
    payloadBytes sl) (j := w.toNat - P.toNat - payloadBytes sl) (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show payloadBytes sl < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (by omega)
  rw [show w.toNat - u.toNat = P.toNat - u.toNat + payloadBytes sl + (w.toNat - P.toNat - payloadBytes sl) by
    omega]
  refine entails_trans ?_ e2
  rw [← sepConj_assoc]
  exact sepConj_mono_left e1

/-! ## The payload chunks up to the room's top -/

/-- The chunks of the slots' payloads, in order, tiling `[u, w)` exactly. -/
def chunksTo : List ClassSlot → List (BitVec 64) → BitVec 64 → BitVec 64 → SepProp
  | sl :: sls, P :: Ps, u, w => ∃∗ m : BitVec 64, chunk sl u m P ∗ chunksTo sls Ps m w
  | _, _, u, w => ⌜u = w⌝

theorem chunksTo_nil (u w : BitVec 64) : chunksTo [] [] u w = ⌜u = w⌝ := rfl

/-- **One chunk more** at the end. -/
theorem chunksTo_snoc : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w w' : BitVec 64) (sl : ClassSlot)
    (P : BitVec 64), Ps.length = sls.length →
    chunksTo sls Ps u w ∗ chunk sl w w' P ⊢ chunksTo (sls ++ [sl]) (Ps ++ [P]) u w'
  | [], [], u, w, w', sl, P, _ => by
    simp only [chunksTo, List.nil_append]
    refine pure_elim fun h => ?_
    subst h
    refine entails_trans ?_ (sepExists_intro w')
    rw [sepConj_comm]
    exact pure_intro rfl
  | sl0 :: sls, P0 :: Ps, u, w, w', sl, P, hl => by
    simp only [chunksTo, List.cons_append]
    rw [sepExists_sepConj]
    refine sepExists_elim fun m => ?_
    refine entails_trans ?_ (sepExists_intro m)
    rw [sepConj_assoc]
    exact sepConj_mono_right (chunksTo_snoc sls Ps m w w' sl P (by simpa using hl))
  | [], _ :: _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl => by simp at hl

/-- The exact tiling is DreadRecords' `chunks`. -/
theorem chunksTo_chunks : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64),
    chunksTo sls Ps u w ⊢ chunks sls Ps u w
  | sl :: sls, P :: Ps, u, w => by
    simp only [chunksTo, chunks]
    refine sepExists_elim fun m => entails_trans ?_ (sepExists_intro m)
    exact sepConj_mono_right (chunksTo_chunks sls Ps m w)
  | [], _, u, w => by
    simp only [chunksTo, chunks]
    rw [← sepConj_emp ⌜u = w⌝]
    refine pure_elim fun h => ?_
    subst h; rw [Nat.sub_self, memRegion_zero]; exact pure_intro (Nat.le_refl _)
  | _ :: _, [], u, w => by
    simp only [chunksTo, chunks]
    rw [← sepConj_emp ⌜u = w⌝]
    refine pure_elim fun h => ?_
    subst h; rw [Nat.sub_self, memRegion_zero]; exact pure_intro (Nat.le_refl _)

/-- The chunks are their bytes. -/
theorem chunksTo_region : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64),
    chunksTo sls Ps u w ⊢ ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat)
  | sl :: sls, P :: Ps, u, w => by
    simp only [chunksTo]
    refine sepExists_elim fun m => ?_
    refine entails_trans (sepConj_mono (chunk_region sl u m P) (chunksTo_region sls Ps m w)) ?_
    rw [sepConj_assoc, sepConj_pure_left_comm]
    refine pure_elim fun h1 => pure_elim fun h2 => ?_
    have hw := w.isLt
    refine entails_trans ?_ (pure_intro (by omega))
    rw [show w.toNat - u.toNat = (m.toNat - u.toNat) + (w.toNat - m.toNat) by omega]
    exact region_join' (by omega) (by omega)
  | [], _, u, w => by
    simp only [chunksTo]
    rw [← sepConj_emp ⌜u = w⌝]
    refine pure_elim fun h => ?_
    subst h; rw [Nat.sub_self, memRegion_zero]
    exact pure_intro (Nat.le_refl _)
  | _ :: _, [], u, w => by
    simp only [chunksTo]
    rw [← sepConj_emp ⌜u = w⌝]
    refine pure_elim fun h => ?_
    subst h; rw [Nat.sub_self, memRegion_zero]
    exact pure_intro (Nat.le_refl _)

/-! ## The SLOT array -/

theorem slotArr_snoc : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (sl : ClassSlot)
    (P : BitVec 64), Ps.length = sls.length →
    slotArr A (sls ++ [sl]) (Ps ++ [P]) =
      slotArr A sls Ps ∗ slotCells (A + BitVec.ofNat 64 (24 * sls.length)) sl P
  | A, [], [], sl, P, _ => by
    simp only [List.nil_append, slotArr, List.length_nil, Nat.mul_zero, BitVec.add_zero, sepConj_emp,
      emp_sepConj]
  | A, sl0 :: sls, P0 :: Ps, sl, P, hl => by
    simp only [List.cons_append, slotArr]
    rw [slotArr_snoc (A + 24#64) sls Ps sl P (by simpa using hl), sepConj_assoc]
    congr 3
    rw [List.length_cons, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | _, [], _ :: _, _, _, hl => by simp at hl
  | _, _ :: _, [], _, _, hl => by simp at hl

theorem slotCells_region (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) (ho : o.toNat + 24 ≤ 2 ^ 64) :
    slotCells o sl P ⊢ memRegion o 24 := by
  have a4 : (o + 4#64).toNat = o.toNat + 4 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have a8 : (o + 8#64).toNat = o.toNat + 8 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have a12 : (o + 12#64).toNat = o.toNat + 12 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have a16 : (o + 16#64).toNat = o.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hs : ∀ (kind m a b : BitVec 32), SlotCells o kind m a b P ⊢ memRegion o 24 := by
    intro kind m a b
    unfold SlotCells
    refine entails_trans (sepConj_mono (pts32_region _ _) (sepConj_mono (pts32_region _ _) (sepConj_mono
      (pts32_region _ _) (sepConj_mono (pts32_region _ _) (pts64_region _ _))))) ?_
    have j1 : memRegion (o + 12#64) 4 ∗ memRegion (o + 16#64) 8 ⊢ memRegion (o + 12#64) 12 :=
      region_join' (i := 4) (j := 8) (by rw [a16, a12]) (by rw [a12]; omega)
    have j2 : memRegion (o + 8#64) 4 ∗ memRegion (o + 12#64) 12 ⊢ memRegion (o + 8#64) 16 :=
      region_join' (i := 4) (j := 12) (by rw [a12, a8]) (by rw [a8]; omega)
    have j3 : memRegion (o + 4#64) 4 ∗ memRegion (o + 8#64) 16 ⊢ memRegion (o + 4#64) 20 :=
      region_join' (i := 4) (j := 16) (by rw [a8, a4]) (by rw [a4]; omega)
    have j4 : memRegion o 4 ∗ memRegion (o + 4#64) 20 ⊢ memRegion o 24 :=
      region_join' (i := 4) (j := 20) a4 (by omega)
    exact entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right j1)))
      (entails_trans (sepConj_mono_right (sepConj_mono_right j2)) (entails_trans (sepConj_mono_right j3) j4))
  cases sl <;> exact hs _ _ _ _

theorem slotArr_region : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)),
    Ps.length = sls.length → A.toNat + 24 * sls.length < 2 ^ 64 →
    slotArr A sls Ps ⊢ memRegion A (24 * sls.length)
  | A, [], [], _, _ => by simp only [slotArr, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | A, sl :: sls, P :: Ps, hl, hA => by
    simp only [slotArr, List.length_cons] at hA ⊢
    have hA' := A.isLt
    have a24 : (A + 24#64).toNat = A.toNat + 24 := by
      rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl]
      apply Nat.mod_eq_of_lt
      omega
    refine entails_trans (sepConj_mono (slotCells_region A sl P (by omega))
      (slotArr_region (A + 24#64) sls Ps (by simpa using hl) (by rw [a24]; omega))) ?_
    rw [show 24 * (sls.length + 1) = 24 + 24 * sls.length by omega]
    exact region_join' a24 (by omega)
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

/-! ## The room at slot `j` -/

/-- The motive positions as u32 cells. -/
abbrev mpWords (sls : List ClassSlot) : List (BitVec 32) := u32s (motPosOf sls)

def RoomS (A M : BitVec 64) (n j : Nat) (sls : List ClassSlot) (Ps : List (BitVec 64)) (top : BitVec 64) :
    SepProp :=
  slotArr A sls Ps ∗ memRegion (A + BitVec.ofNat 64 (24 * j)) (24 * n - 24 * j) ∗
    IbList M (mpWords sls) ∗
    memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length)) (round8 (4 * n) - 4 * (motPosOf sls).length) ∗
    chunksTo sls Ps (M + BitVec.ofNat 64 (round8 (4 * n))) top

theorem round8_le {a m : Nat} (h : a ≤ m) (hm : m % 8 = 0) : round8 a ≤ m := by
  unfold round8; omega

theorem le_round8 (a : Nat) : a ≤ round8 a := by unfold round8; omega

theorem round8_mod (a : Nat) : round8 a % 8 = 0 := by unfold round8; omega

theorem ofNat_toNat_add {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem ibList_snoc (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    IbList a (vs ++ [v]) = IbList a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  simp only [IbList, X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, sepConj_emp]

/-- **The room after the two allocations**: no slot made. -/
theorem roomS_init (A M : BitVec 64) (n : Nat) :
    memRegion A (24 * n) ∗ memRegion M (round8 (4 * n)) ⊢
      RoomS A M n 0 [] [] (M + BitVec.ofNat 64 (round8 (4 * n))) := by
  simp only [RoomS, slotArr, Nat.mul_zero, Nat.sub_zero, motPosOf_nil, List.length_nil, mpWords, List.map_nil,
    IbList, X86WP.Heap.pointsToWords32_nil, chunksTo_nil, emp_sepConj, BitVec.add_zero]
  refine sepConj_mono (entails_refl _) ?_
  rw [sepConj_comm]
  exact pure_intro trivial

theorem chunksTo_region' (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64) :
    chunksTo sls Ps u w ⊢ memRegion u (w.toNat - u.toNat) :=
  entails_trans (chunksTo_region sls Ps u w) (pure_elim fun _ => entails_refl _)

/-- **The room at a `none`**: any bytes from `A` to the top. -/
theorem roomS_region {A M : BitVec 64} {n j : Nat} {sls : List ClassSlot} {Ps : List (BitVec 64)} {top : BitVec 64}
    (hPs : Ps.length = sls.length) (hj : sls.length = j) (hjn : j ≤ n) (hM : M.toNat = A.toNat + 24 * n)
    (htop : M.toNat + round8 (4 * n) ≤ top.toNat) :
    RoomS A M n j sls Ps top ⊢ memRegion A (top.toNat - A.toNat) := by
  unfold RoomS
  have ht := top.isLt
  have hc := motPosOf_length_le sls
  have hr8 := le_round8 (4 * n)
  have a1 := ofNat_toNat_add (a := A) (i := 24 * j) (by omega)
  have a2 := ofNat_toNat_add (a := M) (i := 4 * (motPosOf sls).length) (by omega)
  have a3 := ofNat_toNat_add (a := M) (i := round8 (4 * n)) (by omega)
  refine entails_trans (sepConj_mono (slotArr_region A sls Ps hPs (by omega)) (sepConj_mono_right
    (sepConj_mono (words32_region M _ (by simp only [mpWords, List.length_map]; omega)) (sepConj_mono_right
      (chunksTo_region' _ _ _ _))))) ?_
  simp only [mpWords, List.length_map]
  rw [hj, a3]
  have j1 : memRegion A (24 * j) ∗ memRegion (A + BitVec.ofNat 64 (24 * j)) (24 * n - 24 * j) ⊢
      memRegion A (24 * n) := by
    have := region_join' (a := A) (b := A + BitVec.ofNat 64 (24 * j)) (i := 24 * j) (j := 24 * n - 24 * j) a1
      (by omega)
    rwa [show 24 * j + (24 * n - 24 * j) = 24 * n by omega] at this
  have j2 : memRegion M (4 * (motPosOf sls).length) ∗
      memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length)) (round8 (4 * n) - 4 * (motPosOf sls).length) ⊢
      memRegion M (round8 (4 * n)) := by
    have := region_join' (a := M) (b := M + BitVec.ofNat 64 (4 * (motPosOf sls).length))
      (i := 4 * (motPosOf sls).length) (j := round8 (4 * n) - 4 * (motPosOf sls).length) a2 (by omega)
    rwa [show 4 * (motPosOf sls).length + (round8 (4 * n) - 4 * (motPosOf sls).length) = round8 (4 * n) by omega]
      at this
  have j3 : memRegion A (24 * n) ∗ memRegion M (round8 (4 * n)) ⊢ memRegion A (24 * n + round8 (4 * n)) :=
    region_join' hM (by omega)
  have j4 : memRegion A (24 * n + round8 (4 * n)) ∗
      memRegion (M + BitVec.ofNat 64 (round8 (4 * n))) (top.toNat - (M.toNat + round8 (4 * n))) ⊢
      memRegion A (top.toNat - A.toNat) := by
    have := region_join' (a := A) (b := M + BitVec.ofNat 64 (round8 (4 * n))) (i := 24 * n + round8 (4 * n))
      (j := top.toNat - (M.toNat + round8 (4 * n))) (by rw [a3]; omega) (by omega)
    rwa [show 24 * n + round8 (4 * n) + (top.toNat - (M.toNat + round8 (4 * n))) = top.toNat - A.toNat by omega]
      at this
  refine entails_trans ?_ j4
  refine entails_trans ?_ (sepConj_mono_left j3)
  rw [sepConj_assoc]
  rw [← sepConj_assoc (memRegion A (24 * j))]
  refine sepConj_mono j1 ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left j2

/-- **The room at the end**: DreadRecords' `SlotsReg`. -/
theorem roomS_done {A M : BitVec 64} {n : Nat} {sls : List ClassSlot} {Ps : List (BitVec 64)} {top : BitVec 64}
    (hPs : Ps.length = sls.length) (hj : sls.length = n) (hM : M.toNat = A.toNat + 24 * n)
    (htop : M.toNat + round8 (4 * n) ≤ top.toNat) (hn : n < 2 ^ 32) :
    RoomS A M n n sls Ps top ⊢ SlotsReg sls A M top := by
  unfold RoomS SlotsReg
  refine entails_trans ?_ (sepExists_intro Ps)
  refine entails_trans ?_ (pure_intro ⟨hPs, by rw [hj]; exact hM, by rw [hj]; exact htop, by rw [hj]; exact hn⟩)
  rw [Nat.sub_self, memRegion_zero, emp_sepConj, hj]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (chunksTo_chunks _ _ _ _)))

end ConLecheX86.Prove.F11.Dread.SlotsProof
