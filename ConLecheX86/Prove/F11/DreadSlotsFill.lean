import ConLecheX86.Prove.F11.DreadSlotsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel

set_option linter.unusedVariables false

variable (T : TierI) [XHost]

omit [XHost] in
/-- **The bytes of an allocation of `round8 (4 k)`**: `k` u32 cells of some values (in the store's form, as
`spine_fill` takes them) and the padding. -/
theorem alloc_open (P : BitVec 64) (K : Nat) (h : P.toNat + round8 (4 * K) ≤ 2 ^ 64) :
    memRegion P (round8 (4 * K)) = ∃∗ ws : List (BitVec 32), ⌜ws.length = K⌝ ∗
      (ConLecheX86.Prove.Store.pointsToWords32 P ws ∗
        memRegion (P + BitVec.ofNat 64 (4 * K)) (round8 (4 * K) - 4 * K)) := by
  have hle := le_round8 (4 * K)
  have e : memRegion P (round8 (4 * K)) =
      memRegion P (4 * K) ∗ memRegion (P + BitVec.ofNat 64 (4 * K)) (round8 (4 * K) - 4 * K) := by
    rw [← memRegion_split P (4 * K) _ (by lia)]; congr 1; lia
  rw [e]
  ext hh; constructor
  · intro hp
    have := (sepConj_mono_left (Q := memRegion (P + BitVec.ofNat 64 (4 * K)) (round8 (4 * K) - 4 * K))
      (region_words32 P K (by lia))) hh hp
    rw [sepExists_sepConj] at this
    obtain ⟨ws, hw⟩ := this
    refine ⟨ws, ?_⟩
    dsimp only at hw ⊢
    rw [← p32_eq, ← sepConj_assoc]
    exact hw
  · rintro ⟨ws, hw⟩
    dsimp only at hw
    refine (pure_elim fun hl => ?_) hh hw
    rw [← p32_eq]
    have := words32_region P ws (by lia)
    rw [hl] at this
    exact sepConj_mono_left this

omit [XHost] in
/-- Four free bytes are a u32 cell of some value. -/
theorem mem4_eq (o : BitVec 64) : memRegion o 4 = ∃∗ v : BitVec 32, o ↦₃₂ v := by
  ext hh; constructor
  · exact memRegion_four o hh
  · rintro ⟨v, hv⟩; exact pts32_region o v hh hv

omit [XHost] in
/-- Eight free bytes are a u64 cell of some value. -/
theorem mem8_eq (o : BitVec 64) : memRegion o 8 = ∃∗ v : BitVec 64, o ↦₆₄ v := by
  ext hh; constructor
  · exact memRegion_eight o hh
  · rintro ⟨v, hv⟩; exact pts64_region o v hh hv

omit [XHost] in
/-- **A free SLOT and the bytes after it**: the 4+4+4+4+8 bytes of a SLOT at `o`, then the rest. -/
theorem slot_split (o : BitVec 64) (r : Nat) (h : o.toNat + 24 + r ≤ 2 ^ 64) :
    memRegion o (24 + r) = memRegion o 4 ∗ memRegion (o + 4#64) 4 ∗ memRegion (o + 8#64) 4 ∗
      memRegion (o + 12#64) 4 ∗ memRegion (o + 16#64) 8 ∗ memRegion (o + 24#64) r := by
  have e8 : o + 4#64 + 4#64 = o + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : o + 8#64 + 4#64 = o + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : o + 12#64 + 4#64 = o + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : o + 16#64 + 8#64 = o + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [show 24 + r = 4 + (4 + (4 + (4 + (8 + r)))) by lia,
    memRegion_split o 4 _ (by lia), memRegion_split (o + 4#64) 4 _ (by lia), e8,
    memRegion_split (o + 8#64) 4 _ (by lia), e12, memRegion_split (o + 12#64) 4 _ (by lia), e16,
    memRegion_split (o + 16#64) 8 _ (by lia), e24]

omit [XHost] in
/-- **A motive's chunk from the parameters of its class**: the `|hs|` u32 cells at `P` and their padding hold
the payload `hs.take m` and free bytes to `w = P + round8 (4 |hs|)`. -/
theorem chunk_of_args (P w : BitVec 64) (hs : List Handle) (k : ClassKey) (m : Nat) (hk : k.ds = hs.take m)
    (hw : w.toNat = P.toNat + round8 (4 * hs.length)) (hP : P.toNat + round8 (4 * hs.length) ≤ 2 ^ 64)
    (hf : SlotFits (.motive k)) :
    IbList P (u32s hs) ∗ memRegion (P + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length) ⊢
      chunk (.motive k) P w P := by
  have hle := le_round8 (4 * hs.length)
  have htd : (hs.take m).length + (hs.drop m).length = hs.length := by
    rw [← List.length_append, List.take_append_drop]
  unfold chunk
  simp only [payloadCells, payloadBytes, hk]
  rw [pure_sepConj_of_true ⟨Nat.le_refl _, by rw [hw]; lia, hf⟩, Nat.sub_self, memRegion_zero, emp_sepConj, hw]
  have e1 : P.toNat + round8 (4 * hs.length) - P.toNat - 4 * (hs.take m).length =
      4 * (u32s (hs.drop m)).length + (round8 (4 * hs.length) - 4 * hs.length) := by
    rw [List.length_map]; lia
  have hsplit : u32s hs = u32s (hs.take m) ++ u32s (hs.drop m) := by
    rw [← List.map_append, List.take_append_drop]
  rw [e1, hsplit]
  simp only [IbList]
  rw [WordList.words32_append, sepConj_assoc, List.length_map]
  refine sepConj_mono_right ?_
  refine entails_trans (sepConj_mono_left (words32_region _ _ ?_)) (region_join' ?_ ?_)
  · rw [List.length_map]; lia
  · rw [ofNat_toNat_add (by lia), ofNat_toNat_add (by lia), List.length_map]; lia
  · rw [ofNat_toNat_add (by lia), List.length_map]; lia

omit [XHost] in
/-- **The room one motive further**: the SLOT written at `A + 24 j`, the motive position `j` at `M + 4 c`, the
motive's chunk from the parameters at the old top. -/
theorem roomS_fill (A M : BitVec 64) (n j : Nat) (sls : List ClassSlot) (Ps : List (BitVec 64))
    (top top' : BitVec 64) (k : ClassKey) (hs : List Handle) (m : Nat) (hk : k.ds = hs.take m)
    (hPs : Ps.length = sls.length) (hj : sls.length = j)
    (hw : top'.toNat = top.toNat + round8 (4 * hs.length)) (htop : top.toNat + round8 (4 * hs.length) ≤ 2 ^ 64)
    (hf : SlotFits (.motive k)) :
    slotArr A sls Ps ∗ slotCells (A + BitVec.ofNat 64 (24 * j)) (.motive k) top ∗
      memRegion (A + BitVec.ofNat 64 (24 * (j + 1))) (24 * n - 24 * (j + 1)) ∗
      IbList M (mpWords sls) ∗ ((M + BitVec.ofNat 64 (4 * (motPosOf sls).length)) ↦₃₂ BitVec.ofNat 32 j) ∗
      memRegion (M + BitVec.ofNat 64 (4 * ((motPosOf sls).length + 1)))
        (round8 (4 * n) - 4 * ((motPosOf sls).length + 1)) ∗
      chunksTo sls Ps (M + BitVec.ofNat 64 (round8 (4 * n))) top ∗
      (IbList top (u32s hs) ∗
        memRegion (top + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length)) ⊢
    RoomS A M n (j + 1) (sls ++ [.motive k]) (Ps ++ [top]) top' := by
  simp only [RoomS]
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (chunksTo_snoc sls Ps _ top top' _ top hPs)))))
  rw [slotArr_snoc A sls Ps _ top hPs]
  simp only [mpWords, motPosOf_snoc_motive, List.map_append, List.map_cons, List.map_nil]
  rw [ibList_snoc]
  simp only [List.length_append, List.length_singleton, List.length_map, hj]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (chunk_of_args top top' hs k m hk hw htop hf)))))))) ?_
  simp only [sepConj_assoc]
  xent

end ConLecheX86.Prove.F11.Dread.SlotsProof
