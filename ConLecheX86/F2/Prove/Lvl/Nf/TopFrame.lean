import ConLecheX86.F2.Prove.Lvl.Nf.GoCuts
import ConLecheX86.F2.Prove.Lvl.FlatFrame
import ConLecheX86.F2.Prove.Lvl.FormC
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf.Top

/-! ## Regions and words -/

/-- A region of `8 k` bytes is `k` words. -/
theorem region_words64 : ∀ (n : Nat) (a : BitVec 64), 8 * n ≤ 2 ^ 64 → memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws)
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [pointsToWords64_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, memRegion_split a 8 (8 * n) (by omega), memRegion_eight]
    refine SepProp.entails_trans (sepConj_mono_right (region_words64 n (a + BitVec.ofNat 64 8) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: ws))
    rw [pointsToWords64_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-- Words given back as a region. -/
theorem words64_region : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 → (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | v :: ws, a, h => by
    rw [List.length_cons] at h
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega, memRegion_split a 8 _ (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words64_region ws _ (by omega))

theorem cell32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  rw [pointsTo32_eq]; exact pointsToBytes_memRegion a _

/-- A memory that opens two lists of words. -/
theorem wpS_open2 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {n m : Nat} {C : List (BitVec 32) → SepProp}
    {D : List (BitVec 64) → SepProp} {F : SepProp} (h : ∀ T W, T.length = n → W.length = m → wpS p Q E s (Satisfies (C T ∗ D W ∗ F))) :
    wpS p Q E s (Satisfies ((∃∗ T, ⌜T.length = n⌝ ∗ C T) ∗ (∃∗ W, ⌜W.length = m⌝ ∗ D W) ∗ F)) := by
  intro k hk
  obtain ⟨hh, hp, hc⟩ := hk
  rw [sepExists_sepConj] at hp
  obtain ⟨T, hp⟩ := hp
  dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  obtain ⟨hT, hp⟩ := hp
  rw [sepConj_left_comm, sepExists_sepConj] at hp
  obtain ⟨W, hp⟩ := hp
  dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  obtain ⟨hW, hp⟩ := hp
  exact h T W hT hW k ⟨hh, by rw [sepConj_left_comm]; exact hp, hc⟩

/-! ## The frame -/

/-- The function's own cells: the second handle or the first answer, the first list's two ends. -/
def Own (F : BitVec 64) (v : BitVec 32) (a b : BitVec 64) : SepProp := ((F + 300#64) ↦₃₂ v) ∗ ((F + 312#64) ↦₆₄ a) ∗ ((F + 320#64) ↦₆₄ b)

/-- The frame's bytes, by the parts. -/
theorem frame_parts (F : BitVec 64) : memRegion F 241096 =
    memRegion F 32 ∗ memRegion (F + 32#64) 256 ∗ memRegion (F + 288#64) 4 ∗ memRegion (F + 292#64) 4 ∗ memRegion (F + 296#64) 4 ∗ memRegion (F + 300#64) 4 ∗
      memRegion (F + 304#64) 8 ∗ memRegion (F + 312#64) 8 ∗ memRegion (F + 320#64) 8 ∗ memRegion (F + 328#64) 32768 ∗ memRegion (F + 33096#64) 208000 := by
  have h : ∀ (o a n : Nat), a + n ≤ 2 ^ 64 → memRegion (F + BitVec.ofNat 64 o) (a + n) = memRegion (F + BitVec.ofNat 64 o) a ∗ memRegion (F + BitVec.ofNat 64 (o + a)) n := fun o a n hn => by
    rw [memRegion_split _ a n hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : memRegion F (32 + 241064) = memRegion F 32 ∗ memRegion (F + 32#64) 241064 := memRegion_split F 32 241064 (by decide)
  rw [show (241096 : Nat) = 32 + 241064 from rfl, h0, show (241064 : Nat) = 256 + 240808 from rfl, h 32 256 240808 (by decide), show (240808 : Nat) = 4 + 240804 from rfl,
    h 288 4 240804 (by decide), show (240804 : Nat) = 4 + 240800 from rfl, h 292 4 240800 (by decide), show (240800 : Nat) = 4 + 240796 from rfl, h 296 4 240796 (by decide),
    show (240796 : Nat) = 4 + 240792 from rfl, h 300 4 240792 (by decide), show (240792 : Nat) = 8 + 240784 from rfl, h 304 8 240784 (by decide),
    show (240784 : Nat) = 8 + 240776 from rfl, h 312 8 240776 (by decide), show (240776 : Nat) = 8 + 240768 from rfl, h 320 8 240768 (by decide),
    show (240768 : Nat) = 32768 + 208000 from rfl, h 328 32768 208000 (by decide)]

/-- The table and the pool hold whatever stood there. -/
theorem frame_open (F : BitVec 64) : memRegion F 241096 ⊢
    (∃∗ T : List (BitVec 32), ⌜T.length = 8192⌝ ∗ X86WP.Heap.pointsToWords32 (F + 328#64) T) ∗ (∃∗ W : List (BitVec 64), ⌜W.length = 26000⌝ ∗ ((F + 33096#64) ↦₆₄* W)) ∗
      (memRegion F 32 ∗ memRegion (F + 32#64) 256 ∗ memRegion (F + 288#64) 4 ∗ memRegion (F + 292#64) 4 ∗ memRegion (F + 296#64) 4 ∗ memRegion (F + 300#64) 4 ∗
        memRegion (F + 304#64) 8 ∗ memRegion (F + 312#64) 8 ∗ memRegion (F + 320#64) 8) := by
  rw [frame_parts]
  refine entails_trans ?_ (sepConj_mono (Flat.region_words 8192 _ (by decide)) (sepConj_mono_left (region_words64 26000 _ (by decide))))
  show _ ⊢ memRegion (F + 328#64) 32768 ∗ memRegion (F + 33096#64) 208000 ∗ _
  xent

/-- The frame given back. -/
theorem frame_close {F : BitVec 64} {f : Fr} (h : FrLen f) (v : BitVec 32) (a b : BitVec 64) : FrM F f ∗ Own F v a b ⊢ memRegion F 241096 := by
  rw [frame_parts]
  unfold FrM Limits Tab Own
  have w4 : (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ⊢ memRegion F 32 := words64_region [0#64, 0#64, 0#64, 0#64] F (by decide)
  have wb : ((F + 32#64) ↦₆₄* f.bits) ⊢ memRegion (F + 32#64) 256 := by
    have := words64_region f.bits (F + 32#64) (by rw [h.bits]; decide)
    rwa [h.bits] at this
  have wt : X86WP.Heap.pointsToWords32 (F + 328#64) f.tab ⊢ memRegion (F + 328#64) 32768 := by
    have := ConLecheX86.F2.Prove.F11.Dmatch.Tcm.words32_memRegion f.tab (F + 328#64) (by rw [h.tab]; decide)
    rw [h.tab] at this; exact this
  have wp : ((F + 33096#64) ↦₆₄* f.W) ⊢ memRegion (F + 33096#64) 208000 := by
    have := words64_region f.W (F + 33096#64) (by rw [h.W]; decide)
    rwa [h.W] at this
  refine entails_trans ?_ (sepConj_mono w4 (sepConj_mono wb (sepConj_mono (cell32_region (F + 288#64) f.left) (sepConj_mono (cell32_region (F + 292#64) f.dep)
    (sepConj_mono (cell32_region (F + 296#64) f.np) (sepConj_mono (cell32_region (F + 300#64) v) (sepConj_mono (pointsTo64_memRegion (F + 304#64) (F + 241056#64))
      (sepConj_mono (pointsTo64_memRegion (F + 312#64) a) (sepConj_mono (pointsTo64_memRegion (F + 320#64) b) (sepConj_mono wt wp))))))))))
  xent

/-! ## The first state -/

/-- The frame at the first call. -/
def f0 (T : List (BitVec 32)) (W : List (BitVec 64)) : Fr := ⟨List.replicate 32 0#64, 1000#32, 1000#32, 0#32, T, W⟩

theorem taken_zero (i : Nat) : taken (List.replicate 32 0#64) i = false := by
  unfold taken
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split
  · simp
  · simp

theorem tab_init (st : Store) {T : List (BitVec 32)} (hT : T.length = 8192) : TabOK st (List.replicate 32 0#64) T [] where
  blen := List.length_replicate
  tlen := hT
  most := Nat.zero_le _
  keys := List.nodup_nil
  slots := ⟨[], List.nodup_nil, fun i _ => by rw [taken_zero]; simp, fun i h => by simp at h, rfl, fun p h => by simp at h, fun i h => by simp at h⟩

theorem st_init (st : Store) {T : List (BitVec 32)} {W : List (BitVec 64)} (hT : T.length = 8192) (hW : W.length = 26000) : StOK st (f0 T W) 1000 St.init where
  tab := tab_init st hT
  sum := rfl
  left := rfl
  dep := rfl
  np := rfl
  par := Nat.zero_le _
  wlen := hW
  pool := rfl
  room := Nat.zero_le _
  mem := fun q h => by simp [St.init] at h

/-! ## The zero words -/

theorem eight_zero (a : BitVec 64) : (a ↦₆₄* List.replicate 8 0#64) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) ∗
    ((a + 32#64) ↦₆₄ 0#64) ∗ ((a + 40#64) ↦₆₄ 0#64) ∗ ((a + 48#64) ↦₆₄ 0#64) ∗ ((a + 56#64) ↦₆₄ 0#64) := by
  simp only [List.replicate, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem four_zero (a : BitVec 64) : (a ↦₆₄* [0#64, 0#64, 0#64, 0#64]) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem region4 (a : BitVec 64) : memRegion a 32 = memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 := by
  have h : ∀ (b : BitVec 64) (n : Nat), 8 + n ≤ 2 ^ 64 → memRegion b (8 + n) = memRegion b 8 ∗ memRegion (b + 8#64) n := fun b n hn => memRegion_split b 8 n hn
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, h _ _ (by decide), h _ _ (by decide), h _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end ConLecheX86.F2.Prove.Lvl.Nf.Top
