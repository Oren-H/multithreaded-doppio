import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.ExtKeep.NestLiveC
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7Room
import ConLecheX86.Prove.F11.Nest.Keeps158

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)
variable {L : Leaf.EnvLink T.V}

/-! ## The SEEDS record, frozen -/

/-- **A KEY as `ib_class_seeds` wrote it, frozen to the KEY `ib_nest_seeds` reads** (word 2: `|ds|` low, the
count `sd.2` high, in both). -/
theorem keyMade_freeze (k : BitVec 64) (sd : NestKey × Nat) (dA : BitVec 64)
    (hk : RdOK k 24) (hd : RdOK dA (4 * sd.1.ds.length)) :
    NestSt.Freezes (G4.P3.ClassSeeds.KeyMade k sd dA) (Nest.KeyPRO k sd.1 sd.2) := by
  unfold G4.P3.ClassSeeds.KeyMade
  refine NestSt.Freezes.mono (NestSt.Freezes.sepExists fun kw => NestSt.Freezes.sepConj (NestSt.Freezes.pure _)
    (NestSt.Freezes.sepConj (NestSt.Freezes.words64 k kw) (NestSt.Freezes.sepExists fun vs =>
      NestSt.Freezes.sepConj (NestSt.Freezes.pure _) (NestSt.Freezes.words32 dA vs)))) ?_
  intro h hh
  rw [holds_sepExists_iff] at hh
  obtain ⟨kw, hh⟩ := hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hl, hc, hlv, hd1, hnp, hnds⟩, hh⟩ := hh
  rw [Nest.KeyPRO, holds_sepExists_iff]
  refine ⟨kw, ?_⟩
  rw [pure_sepConj]
  refine ⟨⟨⟨hl, hc, hlv, hnp, hk⟩, hnds⟩, ?_⟩
  refine sepConj_mono_right ?_ h hh
  intro h' hh'
  rw [holds_sepExists_iff] at hh'
  obtain ⟨vs, hh'⟩ := hh'
  rw [pure_sepConj] at hh'
  obtain ⟨hvs, hh'⟩ := hh'
  rw [hd1, HsRO, holds_sepExists_iff]
  refine ⟨vs, ?_⟩
  rw [pure_sepConj]
  have hlen : vs.length = sd.1.ds.length := by rw [← hvs, List.length_map]
  exact ⟨⟨hvs, by rw [hlen]; exact hd⟩, hh'⟩

theorem rdOK_head {A : BitVec 64} {n m : Nat} (h : RdOK A n) (hm : m ≤ n) : RdOK A m := by
  have h0 := h.sub 0 m (by omega)
  rwa [show A + BitVec.ofNat 64 0 = A by simp] at h0

/-- The KEYs as written, frozen to the KEYs read. -/
theorem seedsMade_freeze : ∀ (A : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64)),
    dAs.length = seeds.length → RdOK A (24 * seeds.length) →
    (∀ p ∈ seeds.zip dAs, RdOK p.2 (4 * p.1.1.ds.length)) →
    NestSt.Freezes (G4.P3.ClassSeeds.SeedsMade A seeds dAs) (NestN.SeedsAt A seeds)
  | A, [], [], _, _, _ => by
    simp only [G4.P3.ClassSeeds.SeedsMade, NestN.SeedsAt]; exact NestSt.Freezes.emp
  | A, sd :: ss, dA :: ds, hl, hr, hd => by
    simp only [G4.P3.ClassSeeds.SeedsMade, NestN.SeedsAt]
    have hl' : ds.length = ss.length := by simpa using hl
    refine NestSt.Freezes.sepConj
      (keyMade_freeze A sd dA (rdOK_head hr (by simp only [List.length_cons]; omega))
        (hd (sd, dA) (by simp)))
      (seedsMade_freeze (A + 24#64) ss ds hl'
        (hr.sub 24 (24 * ss.length) (by simp only [List.length_cons]; omega))
        (fun p hp => hd p (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)))
  | A, [], _ :: _, hl, _, _ => by simp at hl
  | A, _ :: _, [], hl, _, _ => by simp at hl

theorem seeds_freeze (Q : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (hl : dAs.length = seeds.length)
    (hQ : RdOK Q (8 + 24 * seeds.length)) (hd : ∀ p ∈ seeds.zip dAs, RdOK p.2 (4 * p.1.1.ds.length))
    (hlt : seeds.length < 2 ^ 64) :
    NestSt.Freezes ((Q ↦₆₄ BitVec.ofNat 64 seeds.length) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs)
      (NestN.SeedsRO Q seeds) := by
  refine NestSt.Freezes.mono (NestSt.Freezes.sepConj (NestSt.Freezes.pointsTo64 _ _)
    (seedsMade_freeze (Q + 8#64) seeds dAs hl (hQ.sub 8 (24 * seeds.length) (by omega)) hd)) ?_
  intro h hh
  rw [NestN.SeedsRO, holds_sepExists_iff]
  refine ⟨BitVec.ofNat 64 seeds.length, ?_⟩
  rw [pure_sepConj]
  refine ⟨⟨?_, rdOK_head hQ (by omega)⟩, hh⟩
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt

theorem seeds_freezeR (Q rt : BitVec 64) (N : Nat) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (hl : dAs.length = seeds.length)
    (hQ : RdOK Q (8 + 24 * seeds.length)) (hd : ∀ p ∈ seeds.zip dAs, RdOK p.2 (4 * p.1.1.ds.length))
    (hlt : seeds.length < 2 ^ 64) (hSN : seeds.length ≤ N) (hN : 24 * N < 2 ^ 64) (hQr : Q.toNat ≤ rt.toNat) :
    NestSt.Freezes ((Q ↦₆₄ BitVec.ofNat 64 seeds.length) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
        memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ∗
        G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt)
      (NestN.SeedsRO Q seeds ∗ anyHeap ∗ PassRoom.RoomSpan Q rt) := by
  have hf1 : NestSt.Freezes ((Q ↦₆₄ BitVec.ofNat 64 seeds.length) ∗
        G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
        memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (N - seeds.length)) ∗
        G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt)
      (NestN.SeedsRO Q seeds ∗ anyHeap) := by
    refine NestSt.Freezes.of_entails (Entails.of_eq (sepConj_assoc _ _ _).symm)
      ((NestSt.Freezes.sepConj (seeds_freeze Q seeds dAs hl hQ hd hlt)
        (NestSt.Freezes.sepConj (freezes_any_memRegion _ _)
          (freezes_any_gaps (G4.P3.ClassSeeds.seedsEnd Q N) seeds dAs rt hl))).mono
        (sepConj_mono_right (fun _ _ => trivial)))
  by_cases hlt' : Q.toNat < rt.toNat
  · exact (PassRoom.freezes_room hf1
      (seeds_fill_lt Q rt (BitVec.ofNat 64 seeds.length) N seeds dAs hl hSN hlt' hN)).mono
      (Entails.of_eq (sepConj_assoc _ _ _))
  · have e : Q = rt := BitVec.eq_of_toNat_eq (by omega)
    subst e
    rw [PassRoom.roomSpan_self, sepConj_emp]
    exact hf1

omit [XHost] in
/-- The classes' `out` bounds the class count: its KEY array `[K, K + 24 |keys|)` lies below `q2`. -/
theorem cbcOut_holds_len {x : G4.P4.CbA} {v : ClassRead × List TargetMajor} {s : MachineData} {rt rt' : BitVec 64}
    {h : Heap} (hh : (G4.P4.cbcOut x v s rt rt').holds h) : 24 * v.2.length < 2 ^ 64 := by
  unfold G4.P4.cbcOut at hh
  obtain ⟨RD, q1, K, q2, O, keys, kw, tms, E, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨-, -, -, -, -, hK, -, -, -, -, -, -, hv, -⟩, -⟩ := hh
  have := q2.isLt
  omega

omit [XHost] in
theorem sat_cbcOut_len {x : G4.P4.CbA} {v : ClassRead × List TargetMajor} {s : MachineData} {rt rt' : BitVec 64}
    {F : SepProp} {m : Mem 64} (hm : m ⊨ G4.P4.cbcOut x v s rt rt' ∗ F) : 24 * v.2.length < 2 ^ 64 := by
  obtain ⟨h, ⟨h1, h2, -, -, hc, -⟩, -⟩ := hm
  exact cbcOut_holds_len hc

/-! ## The NCTX: one copy for the call -/

/-! ## Region 7 -/

end ConLecheX86.Prove.F11.Drv.Pass
