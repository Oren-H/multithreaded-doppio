import ConLecheX86.Prove.F11.Drv.PassRoomSpan
import ConLecheX86.Prove.F11.G4.P3SpecSF
import X86WP.Heap.Bridge

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv

/-! ## Owned cells are owned bytes -/

/-- A 32-bit cell is four owned bytes. -/
theorem r7_pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- An owned u32 list is the owned bytes it occupies. -/
theorem r7_words32_memRegion : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (r7_pts32_memRegion a v)
      (r7_words32_memRegion vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

/-- An owned word list is the owned bytes it occupies. -/
theorem r7_words64_memRegion : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | w :: ws, a, h => by
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length from by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion a w)
      (r7_words64_memRegion ws (a + BitVec.ofNat 64 8) (by omega))

/-! ## The KEYs: their words, and their lists apart -/

/-- The KEYs' `ds` lists as their owned bytes (`4 |ds|` at `dA`), each `ds` shorter than `2 ^ 32` (`KEY_NDS` is a
u32). -/
def SdLists : List (NestKey × Nat) → List (BitVec 64) → SepProp
  | sd :: v, dA :: ds => ⌜sd.1.ds.length < 2 ^ 32⌝ ∗ memRegion dA (4 * sd.1.ds.length) ∗ SdLists v ds
  | [], _ => emp
  | _ :: _, [] => emp

/-- **A KEY as written**: its three words (24 owned bytes) and its list (owned bytes). -/
theorem keyMade_split (k : BitVec 64) (sd : NestKey × Nat) (dA : BitVec 64) :
    G4.P3.ClassSeeds.KeyMade k sd dA ⊢
      memRegion k 24 ∗ (⌜sd.1.ds.length < 2 ^ 32⌝ ∗ memRegion dA (4 * sd.1.ds.length)) := by
  intro h hh
  unfold G4.P3.ClassSeeds.KeyMade at hh
  rw [holds_sepExists_iff] at hh
  obtain ⟨kw, hh⟩ := hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hl, -, -, -, hnds, -⟩, hh⟩ := hh
  have hb : sd.1.ds.length < 2 ^ 32 := by rw [← hnds]; exact BitVec.isLt _
  refine sepConj_mono ?_ ?_ h hh
  · have hw := r7_words64_memRegion kw k (by rw [hl]; decide)
    rw [hl] at hw
    exact hw
  · intro h' hh'
    rw [holds_sepExists_iff] at hh'
    obtain ⟨vs, hh'⟩ := hh'
    rw [pure_sepConj] at hh'
    obtain ⟨hvs, hh'⟩ := hh'
    have hlen : vs.length = sd.1.ds.length := by rw [← hvs, List.length_map]
    rw [pure_sepConj]
    refine ⟨hb, ?_⟩
    rw [← hlen]
    exact r7_words32_memRegion vs dA (by omega) h' hh'

/-- **The KEYs as written**: all their words (one owned run of `24 |seeds|` bytes from `A`) and their lists. -/
theorem seedsMade_split : ∀ (A : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64)),
    dAs.length = seeds.length → 24 * seeds.length ≤ 2 ^ 64 →
    G4.P3.ClassSeeds.SeedsMade A seeds dAs ⊢ memRegion A (24 * seeds.length) ∗ SdLists seeds dAs
  | A, [], [], _, _ => by
    simp only [G4.P3.ClassSeeds.SeedsMade, SdLists, List.length_nil, Nat.mul_zero, memRegion_zero, sepConj_emp]
    exact entails_refl _
  | A, sd :: ss, dA :: ds, hl, hb => by
    simp only [List.length_cons] at hl hb
    simp only [G4.P3.ClassSeeds.SeedsMade, SdLists, List.length_cons]
    rw [show 24 * (ss.length + 1) = 24 + 24 * ss.length by omega,
      memRegion_split A 24 (24 * ss.length) (by omega)]
    refine entails_trans (sepConj_mono (keyMade_split A sd dA)
      (seedsMade_split (A + 24#64) ss ds (by omega) (by omega))) ?_
    exact Entails.of_eq (by ac_rfl)
  | A, [], _ :: _, hl, _ => by simp at hl
  | A, _ :: _, [], hl, _ => by simp at hl

/-! ## The fill -/

/-- **The record part**: the count word, the KEYs' words and the unused KEY slots are `[Q, Q + 8 + 24 N)`. -/
theorem record_fill (Q w : BitVec 64) (N : Nat) (seeds : List (NestKey × Nat)) (hSN : seeds.length ≤ N)
    (hb : 8 + 24 * N ≤ 2 ^ 64) :
    (Q ↦₆₄ w) ∗ memRegion (Q + 8#64) (24 * seeds.length) ∗
      memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ⊢
      memRegion Q (8 + 24 * N) := by
  rw [memRegion_split Q 8 (24 * N) hb,
    show 24 * N = 24 * seeds.length + 24 * (N - seeds.length) by omega,
    memRegion_split (Q + BitVec.ofNat 64 8) (24 * seeds.length) (24 * (N - seeds.length)) (by omega)]
  exact sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)

/-- **The list part**: from `e`, the chain of `SeedsGaps` with the lists between its gaps is the span `[e, rt)`
(each list ending at or below the top, so none wraps). -/
theorem chain_fill : ∀ (e : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64)) (rt : BitVec 64),
    dAs.length = seeds.length →
    (∀ p ∈ seeds.zip dAs, p.2.toNat + 4 * p.1.1.ds.length ≤ rt.toNat) →
    G4.P3.ClassSeeds.SeedsGaps e seeds dAs rt ∗ SdLists seeds dAs ⊢ PassRoom.RoomSpan e rt
  | e, [], [], rt, _, _ => by
    simp only [G4.P3.ClassSeeds.SeedsGaps, SdLists, sepConj_emp]
    intro h hh
    rw [pure_sepConj] at hh
    exact hh.2
  | e, sd :: ss, dA :: ds, rt, hl, hL => by
    simp only [List.length_cons] at hl
    have hL1 : dA.toNat + 4 * sd.1.ds.length ≤ rt.toNat := hL (sd, dA) (by simp)
    have hL2 : ∀ p ∈ ss.zip ds, p.2.toNat + 4 * p.1.1.ds.length ≤ rt.toNat :=
      fun p hp => hL p (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    have hrt := rt.isLt
    have he' : (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat = dA.toNat + 4 * sd.1.ds.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ih := chain_fill (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)) ss ds rt (by omega) hL2
    have hm : memRegion dA (4 * sd.1.ds.length) ⊢
        PassRoom.RoomSpan dA (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)) := by
      unfold PassRoom.RoomSpan
      rw [he', Nat.add_sub_cancel_left]
      exact memRegion_entails_roomBytes _ _
    simp only [G4.P3.ClassSeeds.SeedsGaps, SdLists]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, hg, hs⟩ := hh
    rw [pure_sepConj] at hg
    rw [pure_sepConj] at hs
    obtain ⟨hedA, hg⟩ := hg
    obtain ⟨-, hs⟩ := hs
    have key : (RoomBytes e (dA.toNat - e.toNat) ∗
          G4.P3.ClassSeeds.SeedsGaps (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)) ss ds rt) ∗
        (memRegion dA (4 * sd.1.ds.length) ∗ SdLists ss ds) ⊢ PassRoom.RoomSpan e rt := by
      refine entails_trans ?_ (entails_trans
        (sepConj_mono_right (P := RoomBytes e (dA.toNat - e.toNat)) (sepConj_mono hm ih)) (Entails.of_eq ?_))
      · exact Entails.of_eq (by ac_rfl)
      · rw [PassRoom.roomSpan_join (x := dA) (y := dA + BitVec.ofNat 64 (4 * sd.1.ds.length)) (z := rt)
          (by omega) (by omega)]
        exact PassRoom.roomSpan_join hedA (by omega)
    exact key _ ⟨h1, h2, hd, rfl, hg, hs⟩
  | e, [], _ :: _, _, hl, _ => by simp at hl
  | e, _ :: _, [], _, hl, _ => by simp at hl

/-- **The SEEDS record, its slots and its lists are the span `[Q, rt)`**, given `ClassSeeds.out`'s order facts. -/
theorem seeds_fill (Q rt w : BitVec 64) (N : Nat) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (hl : dAs.length = seeds.length) (hSN : seeds.length ≤ N) (hQ : Q.toNat + 8 + 24 * N ≤ rt.toNat)
    (hL : ∀ p ∈ seeds.zip dAs, p.2.toNat + 4 * p.1.1.ds.length ≤ rt.toNat) :
    (Q ↦₆₄ w) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
      memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ∗
      G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt ⊢ PassRoom.RoomSpan Q rt := by
  have hrt := rt.isLt
  have hE : (G4.P3.ClassSeeds.seedsEnd Q N).toNat = Q.toNat + 8 + 24 * N := by
    simp only [G4.P3.ClassSeeds.seedsEnd, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hrec : (Q ↦₆₄ w) ∗ memRegion (Q + 8#64) (24 * seeds.length) ∗
      memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ⊢
      PassRoom.RoomSpan Q (G4.P3.ClassSeeds.seedsEnd Q N) := by
    unfold PassRoom.RoomSpan
    rw [hE, show Q.toNat + 8 + 24 * N - Q.toNat = 8 + 24 * N by omega]
    exact entails_trans (record_fill Q w N seeds hSN (by omega)) (memRegion_entails_roomBytes _ _)
  refine entails_trans (sepConj_mono_right (sepConj_mono_left
    (seedsMade_split (Q + 8#64) seeds dAs hl (by omega)))) ?_
  refine entails_trans ?_ (entails_trans (sepConj_mono hrec (chain_fill _ seeds dAs rt hl hL))
    (Entails.of_eq (PassRoom.roomSpan_join (x := Q) (y := G4.P3.ClassSeeds.seedsEnd Q N) (z := rt)
      (by omega) (by omega))))
  exact Entails.of_eq (by ac_rfl)

/-! ## The order facts from the heap -/

theorem r7_or_none {α : Type} {o o' : Option α} (h : o.or o' = none) : o = none ∧ o' = none := by
  cases o with
  | none => exact ⟨rfl, h⟩
  | some x => simp at h

/-- **Walking the chain**: a byte `a` below the top that neither the gaps nor the lists hold lies below the chain's
start `e`; and then no list wraps, the chain is ordered from `e`, and every list ends at or below the top. -/
theorem chain_facts : ∀ (e : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (rt a : BitVec 64) (hg hs : Heap), dAs.length = seeds.length → a.toNat < rt.toNat →
    (G4.P3.ClassSeeds.SeedsGaps e seeds dAs rt).holds hg → (SdLists seeds dAs).holds hs →
    hg.phys a = none → hs.phys a = none →
    a.toNat < e.toNat ∧ e.toNat ≤ rt.toNat ∧
      ∀ p ∈ seeds.zip dAs, e.toNat ≤ p.2.toNat ∧ p.2.toNat + 4 * p.1.1.ds.length ≤ rt.toNat
  | e, [], [], rt, a, hg, hs, _, hart, hG, _, hng, _ => by
    simp only [G4.P3.ClassSeeds.SeedsGaps] at hG
    rw [pure_sepConj] at hG
    obtain ⟨her, g, rfl⟩ := hG
    have hnin : ¬ InRegion e (rt.toNat - e.toNat) a := by
      intro hin
      rw [roomHeap_phys, if_pos hin] at hng
      exact absurd hng (by simp)
    unfold InRegion at hnin
    rw [BitVec.toNat_sub] at hnin
    have := a.isLt; have := e.isLt
    refine ⟨by omega, her, by simp⟩
  | e, sd :: ss, dA :: ds, rt, a, hg, hs, hl, hart, hG, hS, hng, hns => by
    simp only [List.length_cons] at hl
    simp only [G4.P3.ClassSeeds.SeedsGaps] at hG
    simp only [SdLists] at hS
    rw [pure_sepConj] at hG
    rw [pure_sepConj] at hS
    obtain ⟨hedA, g1, g2, -, rfl, ⟨g, rfl⟩, hG'⟩ := hG
    obtain ⟨hb, s1, s2, -, rfl, ⟨f, rfl⟩, hS'⟩ := hS
    rw [Heap.union_phys] at hng
    rw [Heap.union_phys] at hns
    obtain ⟨hn1, hn2⟩ := r7_or_none hng
    obtain ⟨hm1, hm2⟩ := r7_or_none hns
    obtain ⟨ih1, ih2, ih3⟩ := chain_facts _ ss ds rt a g2 s2 (by omega) hart hG' hS' hn2 hm2
    have hn1' : ¬ InRegion e (dA.toNat - e.toNat) a := by
      intro hin
      rw [roomHeap_phys, if_pos hin] at hn1
      exact absurd hn1 (by simp)
    have hm1' : ¬ InRegion dA (4 * sd.1.ds.length) a := by
      intro hin
      have hc : (regionHeap dA (4 * sd.1.ds.length) f).phys a = some (.rw (f a)) := by
        show (if InRegion dA (4 * sd.1.ds.length) a then some (HeapCell.rw (f a)) else none) = _
        rw [if_pos hin]
      rw [hc] at hm1
      exact absurd hm1 (by simp)
    unfold InRegion at hn1' hm1'
    rw [BitVec.toNat_sub] at hn1'
    rw [BitVec.toNat_sub] at hm1'
    have he'' : (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat =
        (dA.toNat + 4 * sd.1.ds.length % 2 ^ 64) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt; have := e.isLt; have := dA.isLt; have := rt.isLt
    have hnw : dA.toNat + 4 * sd.1.ds.length < 2 ^ 64 := by omega
    refine ⟨by omega, by omega, ?_⟩
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hedA, show dA.toNat + 4 * sd.1.ds.length ≤ rt.toNat by omega⟩
    · obtain ⟨hp1, hp2⟩ := ih3 p hp
      exact ⟨by omega, hp2⟩
  | e, [], _ :: _, _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | e, _ :: _, [], _, _, _, _, hl, _, _, _, _, _ => by simp at hl

theorem seeds_facts {Q rt w : BitVec 64} {N : Nat} {seeds : List (NestKey × Nat)} {dAs : List (BitVec 64)}
    {F : SepProp} {h : Heap} (hl : dAs.length = seeds.length) (hQr : Q.toNat < rt.toNat) (hN : 24 * N < 2 ^ 64)
    (hh : ((Q ↦₆₄ w) ∗ ((G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt ∗
      SdLists seeds dAs) ∗ F)).holds h) :
    Q.toNat + 8 + 24 * N ≤ rt.toNat ∧ ∀ p ∈ seeds.zip dAs, p.2.toNat + 4 * p.1.1.ds.length ≤ rt.toNat := by
  obtain ⟨h1, h2, hd, -, hW, hC⟩ := hh
  obtain ⟨f, rfl⟩ := pointsTo64_memRegion Q w h1 hW
  obtain ⟨hc, hf, -, rfl, ⟨hg, hs, -, rfl, hG, hS⟩, -⟩ := hC
  have hin : InRegion Q 8 Q := by unfold InRegion; simp
  have hQ : (regionHeap Q 8 f).phys Q = some (.rw (f Q)) := by
    show (if InRegion Q 8 Q then some (HeapCell.rw (f Q)) else none) = _
    rw [if_pos hin]
  have hn : ((hg.union hs).union hf).phys Q = none := by
    rcases hd.1 Q with h0 | h0 | ⟨b, hb1, -⟩
    · rw [hQ] at h0; exact absurd h0 (by simp)
    · exact h0
    · rw [hQ] at hb1; exact absurd hb1 (by simp)
  rw [Heap.union_phys] at hn
  obtain ⟨hn1, -⟩ := r7_or_none hn
  rw [Heap.union_phys] at hn1
  obtain ⟨hng, hns⟩ := r7_or_none hn1
  obtain ⟨h1', h2', h3'⟩ := chain_facts _ seeds dAs rt Q hg hs hl hQr hG hS hng hns
  simp only [G4.P3.ClassSeeds.seedsEnd, BitVec.toNat_add, BitVec.toNat_ofNat] at h1' h2'
  have := Q.isLt; have := rt.isLt
  exact ⟨by omega, fun p hp => (h3' p hp).2⟩

/-- **Region 7's fill**: with `Q` below the top and the KEY count bounded, the SEEDS record, its slots and its
lists are the span `[Q, rt)` (the order facts read off the heap, `seeds_facts`). -/
theorem seeds_fill_lt (Q rt w : BitVec 64) (N : Nat) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (hl : dAs.length = seeds.length) (hSN : seeds.length ≤ N) (hQr : Q.toNat < rt.toNat) (hN : 24 * N < 2 ^ 64) :
    (Q ↦₆₄ w) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
      memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ∗
      G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt ⊢ PassRoom.RoomSpan Q rt := by
  intro h hh
  have hent : (Q ↦₆₄ w) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
      memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ∗
      G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt ⊢
      (Q ↦₆₄ w) ∗ ((G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt ∗
        SdLists seeds dAs) ∗ (memRegion (Q + 8#64) (24 * seeds.length) ∗
          memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)))) := by
    refine entails_trans (sepConj_mono_right (sepConj_mono_left
      (seedsMade_split (Q + 8#64) seeds dAs hl (by omega)))) ?_
    exact Entails.of_eq (by ac_rfl)
  obtain ⟨hf1, hf2⟩ := seeds_facts hl hQr hN (hent h hh)
  exact seeds_fill Q rt w N seeds dAs hl hSN hf1 hf2 h hh

/-! ## The parts given up freeze to `anyHeap` -/

theorem freezes_any_memRegion (a : BitVec 64) (n : Nat) : NestSt.Freezes (memRegion a n) anyHeap := by
  rintro h ⟨f, rfl⟩
  exact ⟨Lend.Plain.of_mapped rfl, trivial⟩

theorem freezes_any_roomBytes (a : BitVec 64) (n : Nat) : NestSt.Freezes (RoomBytes a n) anyHeap := by
  rintro h ⟨g, rfl⟩
  exact ⟨Lend.Plain.of_mapped rfl, trivial⟩

theorem freezes_any_gaps : ∀ (e : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (rt : BitVec 64), dAs.length = seeds.length →
    NestSt.Freezes (G4.P3.ClassSeeds.SeedsGaps e seeds dAs rt) anyHeap
  | e, [], [], rt, _ => by
    simp only [G4.P3.ClassSeeds.SeedsGaps]
    exact (NestSt.Freezes.sepConj (NestSt.Freezes.pure _) (freezes_any_roomBytes _ _)).mono
      (fun _ _ => trivial)
  | e, sd :: ss, dA :: ds, rt, hl => by
    simp only [List.length_cons] at hl
    simp only [G4.P3.ClassSeeds.SeedsGaps]
    exact (NestSt.Freezes.sepConj (NestSt.Freezes.pure _) (NestSt.Freezes.sepConj (freezes_any_roomBytes _ _)
      (freezes_any_gaps _ ss ds rt (by omega)))).mono (fun _ _ => trivial)
  | e, [], _ :: _, _, hl => by simp at hl
  | e, _ :: _, [], _, hl => by simp at hl

end ConLecheX86.Prove.F11.Drv.Pass
