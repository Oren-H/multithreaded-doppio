import ConLecheX86.Prove.F11.G4.P0bCLFacts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

namespace ConLecheX86.Prove.F11.G4.P0bREcc

/-! ## Replacing the bytes of an owned array inside an exact owned region -/

theorem bytes_disj_swap {A : BitVec 64} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length) {K : Heap}
    (hd : (Heap.bytesK .rw A bs).Disjoint K) : (Heap.bytesK .rw A bs').Disjoint K := by
  refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
  by_cases hx : (x - A).toNat < bs.length
  · have h1 := hd.1 x
    simp only [Heap.bytesK, dif_pos hx] at h1
    rcases h1 with h1 | h1 | ⟨b, h1, -⟩
    · exact absurd h1 (by simp)
    · exact Or.inr (Or.inl h1)
    · cases h1
  · left
    simp only [Heap.bytesK, dif_neg (show ¬ (x - A).toNat < bs'.length by lia)]

theorem region_swap {A rt : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length)
    {K : Heap} (hr : (memRegion rt n).holds ((Heap.bytesK .rw A bs).union K)) :
    (memRegion rt n).holds ((Heap.bytesK .rw A bs').union K) := by
  obtain ⟨f, hf⟩ := hr
  have hp := congrArg Heap.phys hf
  have hm := congrArg Heap.mapped hf
  refine ⟨fun x => if hx : (x - A).toNat < bs'.length then bs'[(x - A).toNat] else f x, ?_⟩
  show _ = regionHeap rt n _
  apply Heap.ext
  · funext x
    have hpx := congrFun hp x
    simp only [Heap.union_phys, regionHeap] at hpx ⊢
    by_cases hx : (x - A).toNat < bs'.length
    · have hx' : (x - A).toNat < bs.length := by lia
      simp only [Heap.bytesK, dif_pos hx', Option.some_or] at hpx
      simp only [Heap.bytesK, dif_pos hx, Option.some_or]
      by_cases hin : InRegion rt n x
      · simp [hin, hx]
      · simp [hin] at hpx
    · have hx' : ¬ (x - A).toNat < bs.length := by lia
      simp only [Heap.bytesK, dif_neg hx', Option.none_or] at hpx
      simp only [Heap.bytesK, dif_neg hx, Option.none_or]
      try simp only [hx, dite_false]
      exact hpx
  · funext x
    have hmx := congrFun hm x
    simp only [Heap.union_mapped, Heap.bytesK_mapped] at hmx ⊢
    exact hmx

/-- **The bytes of an owned array beside `K`, inside an exact owned region, may be replaced.** -/
theorem bytes_frame_swap {A rt : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length)
    {K : SepProp} (h : ((A ↦ₛ bs) ∗ K) ⊢ memRegion rt n) : ((A ↦ₛ bs') ∗ K) ⊢ memRegion rt n := by
  intro hh hx
  obtain ⟨h1, h2, hd, rfl, h1x, h2k⟩ := hx
  obtain ⟨hlen, rfl⟩ := pointsToBytes_holds.1 h1x
  have hd0 : (Heap.bytesK .rw A bs).Disjoint h2 := bytes_disj_swap hl.symm hd
  have hr := h _ ⟨_, h2, hd0, rfl, pointsToBytes_holds.2 ⟨by lia, rfl⟩, h2k⟩
  exact region_swap hl hr

/-! ## u32 lists as bytes -/

/-- The bytes of a u32 list, little-endian. -/
def w32bytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | v :: vs => bytesW .W32 v ++ w32bytes vs

theorem w32bytes_length (vs : List (BitVec 32)) : (w32bytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [w32bytes, List.length_append, bytesW_length, ih, List.length_cons]
    show 4 + 4 * vs.length = 4 * (vs.length + 1); lia

theorem ptw32_eq_bytes (A : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 A vs = (A ↦ₛ w32bytes vs) := by
  induction vs generalizing A with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, w32bytes, pointsToBytes_append, ih,
      ← ptsW_eq .W32 A v, bytesW_length]
    rfl

/-- **A u32 list inside the room's records rewritten with one of the same length** (the records `F ∗ list` with the
remainder `J` still make up the bytes `[rt, rt')`). -/
theorem w32_room_swap {F J : SepProp} {A rt : BitVec 64} {n : Nat} {vs vs' : List (BitVec 32)}
    (hl : vs'.length = vs.length)
    (h : (F ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs) ∗ J ⊢ memRegion rt n) :
    (F ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs') ∗ J ⊢ memRegion rt n := by
  have e : ∀ X : SepProp, (F ∗ X) ∗ J = X ∗ (F ∗ J) := fun X => by ac_rfl
  rw [e, ptw32_eq_bytes] at h ⊢
  exact bytes_frame_swap (by rw [w32bytes_length, w32bytes_length, hl]) h

/-! ## An owned u32 list around the cell at an index register -/

theorem words32_splitB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs =
      ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 a (vs.take j.toNat) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mul_comm]
  have := ConLecheX86.Prove.Store.words32_cell a vs j.toNat hj
  rw [e] at this; exact this

theorem words32_setB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) (v : BitVec 32) :
    ((a + j * 4#64) ↦₃₂ v) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 a (vs.take j.toNat) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) =
      ConLecheX86.Prove.Store.pointsToWords32 a (vs.set j.toNat v) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mul_comm]
  have := ConLecheX86.Prove.Store.words32_cell_set a vs j.toNat hj v
  rw [e] at this; exact this

/-! ## Existentials with a pure fact, as a subtype (opened in one step) -/

theorem sat_pure_sepConj {φ : Prop} {P : SepProp} {m : Mem 64} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ m ⊨ P := by
  rw [pure_sepConj]
  exact ⟨fun ⟨h, ⟨hφ, hp⟩, hk⟩ => ⟨hφ, h, hp, hk⟩, fun ⟨hφ, h, hp, hk⟩ => ⟨h, ⟨hφ, hp⟩, hk⟩⟩

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hk⟩ => ⟨x, h, hx, hk⟩, fun ⟨x, h, hx, hk⟩ => ⟨h, ⟨x, hx⟩, hk⟩⟩

theorem sepExists_pure_eq {α : Type _} (p : α → Prop) (P : α → SepProp) :
    (∃∗ x, ⌜p x⌝ ∗ P x) = ∃∗ y : {x // p x}, P y.1 := by
  ext h; constructor
  · rintro ⟨x, hx⟩; dsimp only at hx; rw [pure_sepConj] at hx; exact ⟨⟨x, hx.1⟩, hx.2⟩
  · rintro ⟨⟨x, hpx⟩, hx⟩; refine ⟨x, ?_⟩; dsimp only; rw [pure_sepConj]; exact ⟨hpx, hx⟩

theorem hsRO_sub [XHost] (L : BitVec 64) (hs : List Handle) :
    HsRO L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      ConLecheX86.Prove.F9.pointsToWords32RO L y.1 := by
  unfold HsRO; exact sepExists_pure_eq _ _

theorem roomHas_sub (rt rt' : BitVec 64) (R : SepProp) :
    P2.RoomHas rt rt' R = ∃∗ y : {J : SepProp // R ∗ J ⊢ memRegion rt (rt'.toNat - rt.toNat)}, R ∗ y.1 := by
  unfold P2.RoomHas; exact sepExists_pure_eq _ _

theorem hsOut_sub [XHost] (L : BitVec 64) (hs : List Handle) :
    P1.HsOut L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      X86WP.Heap.pointsToWords32 L y.1 := by
  unfold P1.HsOut; exact sepExists_pure_eq _ _

/-! ## The entry frame: four pushed words, 15 locals -/

/-- `k` u64 cells are a list of `k` words. -/
theorem cells_words : ∀ (k : Nat) (a : BitVec 64),
    cells a k = ∃∗ y : {lw : List (BitVec 64) // lw.length = k}, a ↦₆₄* y.1
  | 0, a => by
    rw [cells_zero]; ext h; constructor
    · intro hh; exact ⟨⟨[], rfl⟩, hh⟩
    · rintro ⟨⟨lw, hl⟩, hx⟩
      rw [List.length_eq_zero_iff] at hl; subst hl; exact hx
  | k + 1, a => by
    rw [cells_succ]; ext h; constructor
    · rintro ⟨v, h1, h2, hd, hu, hv1, hv2⟩
      rw [cells_words k] at hv2
      obtain ⟨⟨lw, hl⟩, hw⟩ := hv2
      exact ⟨⟨v :: lw, by simp [hl]⟩, h1, h2, hd, hu, hv1, hw⟩
    · rintro ⟨⟨lw, hl⟩, hx⟩
      match lw, hl with
      | v :: lw, hl =>
        dsimp only at hx
        rw [pointsToWords64_cons] at hx
        obtain ⟨h1, h2, hd, hu, hv1, hv2⟩ := hx
        refine ⟨v, h1, h2, hd, hu, hv1, ?_⟩
        rw [cells_words k]
        exact ⟨⟨lw, by simpa using hl⟩, hv2⟩

/-- `8 k` owned bytes are a list of `k` u64 words. -/
theorem region_lw (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) = ∃∗ y : {lw : List (BitVec 64) // lw.length = k}, a ↦₆₄* y.1 := by
  rw [memRegion_cells a k h]; exact cells_words k a

/-- The stack below `r` for `ib_class_gen_rule`'s frame: the four pushes (`r - 8` .. `r - 32`), the local word at
`r - 152` (`[rsp]` after `subq $120`), the other 14 locals' 112 bytes, the rest. -/
theorem frameG {lo r : BitVec 64} (h : lo.toNat + 152 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 152#64) 8 ∗ (memRegion (r - 144#64) 112 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 152#64).toNat - lo.toNat)))))) := by
  have hr := r.isLt
  have s1 := memRegion_split (r - 152#64) 8 144 (by decide)
  have s2 := memRegion_split (r - 144#64) 112 32 (by decide)
  have s3 := memRegion_split (r - 32#64) 8 24 (by decide)
  have s4 := memRegion_split (r - 24#64) 8 16 (by decide)
  have s5 := memRegion_split (r - 16#64) 8 8 (by decide)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4 s5
  rw [show r - 152#64 + BitVec.ofNat 64 8 = r - 144#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s1
  rw [show r - 144#64 + BitVec.ofNat 64 112 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s2
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s3
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s4
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s5
  have e4 : r.toNat - 152 - lo.toNat = (r - 152#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 152) h, e4]
  show memRegion (r - 152#64) 152 ∗ _ = _
  rw [s1, s2, s3, s4, s5]
  simp only [sepConj_assoc]

/-- A CCT read-only, its pure part as a subtype. -/
theorem cctRO_sub [XHost] (a : BitVec 64) (x : ConLecheX86.Model.Ind.ClassCtor) :
    CctRO a x = ∃∗ y : {cw : List (BitVec 64) // CctOK x cw ∧ RdOK a 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)},
      (a ↦₆₄ᵣ* y.1) ∗ (cctKinds y.1 ↦₆₄ᵣ* x.kinds.map kindWord) := by
  unfold CctRO; exact sepExists_pure_eq _ _

end ConLecheX86.Prove.F11.G4.P0bREcc
