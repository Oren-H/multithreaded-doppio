import ConLecheX86.Prove.F11.HoleMLib

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Model.Ind ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

/-! ## Read-only coverage -/

theorem union_ro {h1 h2 : Heap} (hd : h1.Disjoint h2) {a : BitVec 64}
    (h : (∃ b, h1.phys a = some (.ro b)) ∨ (∃ b, h2.phys a = some (.ro b))) :
    ∃ b, (h1.union h2).phys a = some (.ro b) := by
  show ∃ b, (h1.phys a).or (h2.phys a) = some (.ro b)
  rcases h with ⟨b, h⟩ | ⟨b, h⟩
  · exact ⟨b, by rw [h]; rfl⟩
  · cases e : h1.phys a with
    | none => exact ⟨b, by rw [h]; rfl⟩
    | some c =>
      have := hd.1 a
      rw [e, h] at this
      rcases this with h0 | h0 | ⟨b', h3, -⟩
      · cases h0
      · cases h0
      · exact ⟨b', by rw [h3]; rfl⟩

theorem cov8 {a : BitVec 64} {v : BitVec 8} {h : Heap} (hh : (pointsTo8RO a v).holds h) :
    ∃ b, h.phys a = some (.ro b) := by
  have e : h = Heap.singletonRO a v := hh
  subst e
  exact ⟨v, by simp [Heap.singletonRO]⟩

theorem cov32 (v : BitVec 32) (A : BitVec 64) (h : Heap) (hh : (A ↦₃₂ᵣ v).holds h) (o : Nat) (ho : o < 4) :
    ∃ b, h.phys (A + BitVec.ofNat 64 o) = some (.ro b) := by
  obtain ⟨h0, h', hd0, rfl, p0, hh'⟩ := hh
  obtain ⟨h1, h'', hd1, rfl, p1, hh''⟩ := hh'
  obtain ⟨h2, h3, hd2, rfl, p2, p3⟩ := hh''
  rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3) with rfl | rfl | rfl | rfl
  · exact union_ro hd0 (Or.inl (cov8 p0))
  · exact union_ro hd0 (Or.inr (union_ro hd1 (Or.inl (cov8 p1))))
  · exact union_ro hd0 (Or.inr (union_ro hd1 (Or.inr (union_ro hd2 (Or.inl (cov8 p2))))))
  · exact union_ro hd0 (Or.inr (union_ro hd1 (Or.inr (union_ro hd2 (Or.inr (cov8 p3))))))

theorem words32RO_cov : ∀ (vs : List (BitVec 32)) (A : BitVec 64) (h : Heap), (A ↦₃₂ᵣ* vs).holds h →
    ∀ o, o < 4 * vs.length → ∃ b, h.phys (A + BitVec.ofNat 64 o) = some (.ro b)
  | [], _, _, _, o, ho => by simp at ho
  | v :: vs, A, h, hh, o, ho => by
    obtain ⟨h1, h2, hd, rfl, hp, hq⟩ := hh
    rcases Nat.lt_or_ge o 4 with h4 | h4
    · exact union_ro hd (Or.inl (cov32 v A h1 hp o h4))
    · obtain ⟨b, hb⟩ := words32RO_cov vs (A + 4#64) h2 hq (o - 4) (by simp at ho; omega)
      rw [show A + 4#64 + BitVec.ofNat 64 (o - 4) = A + BitVec.ofNat 64 o by
        rw [BitVec.add_assoc]; congr 1
        change BitVec.ofNat 64 4 + BitVec.ofNat 64 (o - 4) = BitVec.ofNat 64 o
        rw [BitVec.ofNat_add_ofNat]; congr 1; omega] at hb
      exact union_ro hd (Or.inr ⟨b, hb⟩)

theorem region_rw {B : BitVec 64} {n : Nat} {h : Heap} (hh : (memRegion B n).holds h) (j : Nat) (hj : j < n)
    (hj64 : j < 2 ^ 64) : ∃ c, h.phys (B + BitVec.ofNat 64 j) = some (.rw c) := by
  obtain ⟨f, hf⟩ := hh
  have e : h = regionHeap B n f := hf
  subst e
  refine ⟨f (B + BitVec.ofNat 64 j), ?_⟩
  have e : B + BitVec.ofNat 64 j - B = BitVec.ofNat 64 j := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hin : InRegion B n (B + BitVec.ofNat 64 j) := by
    show (B + BitVec.ofNat 64 j - B).toNat < n
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
    exact hj
  simp only [regionHeap, hin, ite_true]

/-- **A read-only u32 list beside 16 owned bytes covers less than `2^64 - 15` bytes.** -/
theorem ro32_small {A B : BitVec 64} {vs : List (BitVec 32)} {n : Nat} (hn : 16 ≤ n) {h : Heap}
    (hh : ((A ↦₃₂ᵣ* vs) ∗ memRegion B n).holds h) : 4 * vs.length + 15 < 2 ^ 64 := by
  obtain ⟨h1, h2, hd, -, hp, hq⟩ := hh
  refine Classical.byContradiction fun hc => ?_
  have key : ∀ o j, o < 4 * vs.length → j < 16 → A + BitVec.ofNat 64 o = B + BitVec.ofNat 64 j → False := by
    intro o j ho hj he
    obtain ⟨b, hb⟩ := words32RO_cov vs A h1 hp o ho
    obtain ⟨c, hc'⟩ := region_rw hq j (by omega) (by omega)
    have := hd.1 (A + BitVec.ofNat 64 o)
    rw [hb, he, hc'] at this
    rcases this with h0 | h0 | ⟨b', -, h4⟩
    · cases h0
    · cases h0
    · cases h4
  have hA := A.isLt
  have hB := B.isLt
  rcases Nat.lt_or_ge (B - A).toNat (4 * vs.length) with hlt | hge
  · exact key (B - A).toNat 0 hlt (by omega) (by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, BitVec.add_zero])
  · have hd' : (B - A).toNat = (2 ^ 64 - A.toNat + B.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub]
    refine key 0 (2 ^ 64 - (B - A).toNat) (by omega) (by omega) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hd']
    omega

theorem ro32_small_sat {A B : BitVec 64} {vs : List (BitVec 32)} {n : Nat} (hn : 16 ≤ n) {m : Mem 64}
    (hm : m ⊨ (A ↦₃₂ᵣ* vs) ∗ memRegion B n) : 4 * vs.length + 15 < 2 ^ 64 := by
  obtain ⟨h, hh, -⟩ := hm
  exact ro32_small hn hh

/-! ## The holes of a PROG around the hole `i` -/

variable [XHost] in
theorem holesRO_split : ∀ (i : Nat) (H : BitVec 64) (prog : List NestHole), i < prog.length →
    HolesRO H prog = HolesRO H (prog.take i) ∗ HoleRO (H + BitVec.ofNat 64 (32 * i)) (prog.getD i default) ∗
      HolesRO (H + BitVec.ofNat 64 (32 * i) + 32#64) (prog.drop (i + 1))
  | 0, H, hl :: hs, _ => by
    simp only [List.take_zero, HolesRO, emp_sepConj, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
      Nat.mul_zero]
    rw [show H + BitVec.ofNat 64 0 = H from BitVec.add_zero H]
  | i + 1, H, hl :: hs, hi => by
    rw [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, HolesRO, HolesRO,
      holesRO_split i (H + 32#64) hs (by simp at hi; omega), sepConj_assoc]
    have e : H + 32#64 + BitVec.ofNat 64 (32 * i) = H + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 32 + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (32 * (i + 1))
      rw [BitVec.ofNat_add_ofNat]; congr 1; omega
    rw [e]

/-! ## An owned u32 list is an owned region -/

theorem pointsTo32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem words32_region : ∀ (a : BitVec 64) (l : List (BitVec 32)), 4 * l.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a l ⊢ memRegion a (4 * l.length)
  | a, [], _ => by
    rw [X86WP.Heap.pointsToWords32_nil]
    intro h hh
    refine ⟨fun _ => 0#8, ?_⟩
    show h = regionHeap a 0 _
    have e : h = Heap.empty := hh
    rw [e]; simp only [Heap.empty, regionHeap, InRegion, Nat.not_lt_zero, ite_false]
  | a, v :: l, hl => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (l.length + 1) = 4 + 4 * l.length by omega,
      memRegion_split a 4 (4 * l.length) (by simp at hl; omega)]
    exact sepConj_mono (pointsTo32_region a v) (words32_region (a + 4#64) l (by simp at hl; omega))

end ConLecheX86.Prove.F11.Rfv.HoleM
