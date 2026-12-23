import ConLecheX86.Prove.F11.G4T.MSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11

/-- `P` owns the byte `x` read-write in every heap it holds of. -/
def Owns (P : SepProp) (x : BitVec 64) : Prop := ∀ h, P.holds h → ∃ c, h.phys x = some (.rw c)

/-- `P` holds of no heap. -/
def Never (P : SepProp) : Prop := ∀ h, ¬ P.holds h

theorem Owns.region {a x : BitVec 64} {n : Nat} (hx : InRegion a n x) : Owns (memRegion a n) x := by
  intro h hh
  obtain ⟨f, hf⟩ := hh
  subst hf
  exact ⟨f x, by simp [regionHeap, hx]⟩

theorem Owns.ent {P Q : SepProp} {x : BitVec 64} (he : P ⊢ Q) (h : Owns Q x) : Owns P x :=
  fun hp hh => h hp (he hp hh)

theorem Owns.left {P Q : SepProp} {x : BitVec 64} (h : Owns P x) : Owns (P ∗ Q) x := by
  rintro _ ⟨h1, h2, -, rfl, hp, -⟩
  obtain ⟨c, hc⟩ := h h1 hp
  exact ⟨c, by simp [Heap.union, hc]⟩

theorem Owns.right {P Q : SepProp} {x : BitVec 64} (h : Owns Q x) : Owns (P ∗ Q) x := by
  rintro _ ⟨h1, h2, hd, rfl, -, hq⟩
  obtain ⟨c, hc⟩ := h h2 hq
  have h1n : h1.phys x = none := by
    rcases hd.1 x with h0 | h0 | ⟨b, -, h0⟩
    · exact h0
    · rw [hc] at h0; cases h0
    · rw [hc] at h0; cases h0
  exact ⟨c, by simp [Heap.union, h1n, hc]⟩

theorem Owns.ex {α : Sort _} {P : α → SepProp} {x : BitVec 64} (h : ∀ y, Owns (P y) x) : Owns (∃∗ y, P y) x := by
  rintro hh ⟨y, hy⟩
  exact h y hh hy

theorem Owns.pure {φ : Prop} {P : SepProp} {x : BitVec 64} (h : φ → Owns P x) : Owns (⌜φ⌝ ∗ P) x := by
  intro hh hp
  rw [pure_sepConj] at hp
  exact h hp.1 hh hp.2

theorem Owns.pure_only {φ : Prop} {x : BitVec 64} (h : ¬ φ) : Owns (⌜φ⌝ : SepProp) x := by
  rintro _ ⟨-, hφ⟩
  exact absurd hφ h

theorem Owns.cell64 (a v : BitVec 64) : Owns (a ↦₆₄ v) a :=
  Owns.ent (pointsTo64_memRegion a v) (Owns.region (by simp [InRegion]))

theorem Never.split {P Q : SepProp} {x : BitVec 64} (hp : Owns P x) (hq : Owns Q x) : Never (P ∗ Q) := by
  rintro _ ⟨h1, h2, hd, -, h1p, h2q⟩
  obtain ⟨c1, e1⟩ := hp h1 h1p
  obtain ⟨c2, e2⟩ := hq h2 h2q
  rcases hd.1 x with h0 | h0 | ⟨b, h0, -⟩ <;> simp [e1, e2] at h0

theorem Never.right {P Q : SepProp} (h : Never Q) : Never (P ∗ Q) := by
  rintro _ ⟨h1, h2, -, -, -, hq⟩
  exact h h2 hq

/-- An owned list of words is owned bytes. -/
theorem words64_region : ∀ (a : BitVec 64) (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | a, w :: ws, hl => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 _ (by simp only [List.length_cons] at hl; omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words64_region _ ws (by simp only [List.length_cons] at hl; omega))

/-- An owned list of 32-bit cells is owned bytes. -/
theorem words32_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil => rw [Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 _ (by simp at h; omega)]
    refine sepConj_mono ?_ (ih _ (by simp at h; omega))
    have := pointsToBytes_memRegion a (unpack32 v)
    rw [← pointsTo32_eq_pointsToBytes, unpack32_length] at this
    exact this

theorem sub_toNat_of_le {x b : BitVec 64} (h : b.toNat ≤ x.toNat) : (x - b).toNat = x.toNat - b.toNat := by
  have := x.isLt; have := b.isLt
  rw [BitVec.toNat_sub]; omega

theorem sub_toNat_of_lt {x b : BitVec 64} (h : x.toNat < b.toNat) : (x - b).toNat = x.toNat + 2 ^ 64 - b.toNat := by
  have := x.isLt; have := b.isLt
  rw [BitVec.toNat_sub]; omega

theorem add_toNat_of_lt {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h]

/-- **Without the bound, `ib_target_major_of`'s `out` owns every byte.** -/
theorem out_owns {a : G4T.IbTargetMajorOf.Args} {v : TargetMajor} {s : MachineData} {rt rt' : BitVec 64}
    (hn : ¬ rt.toNat + 64 ≤ rt'.toNat) (hle : rt.toNat ≤ rt'.toNat) (x : BitVec 64) :
    Owns (G4T.IbTargetMajorOf.out a v s rt rt') x := by
  unfold G4T.IbTargetMajorOf.out
  refine Owns.ex fun tm => Owns.pure fun ⟨hTm, _⟩ => ?_
  have hl : tm.length = 8 := hTm.len
  by_cases hx : InRegion rt 64 x
  · refine Owns.left (Owns.ent ?_ (Owns.region hx))
    have := words64_region rt tm (by omega)
    rwa [hl] at this
  · refine Owns.right ?_
    unfold G4T.IbTargetMajorOf.MajRest
    split
    · refine Owns.pure_only fun ⟨he, _⟩ => ?_
      subst he
      have := rt.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn hle
      omega
    · refine Owns.ex fun avs => Owns.ex fun c => Owns.pure fun ⟨_, _, _, hrc⟩ => ?_
      by_cases hx2 : InRegion (rt + 64#64) (4 * avs.length) x
      · exact Owns.left (Owns.ent (words32_region _ _ (by have := c.isLt; omega)) (Owns.region hx2))
      · refine Owns.right ?_
        unfold Nest.CtsOut
        refine Owns.ex fun cw => Owns.pure fun ⟨_, _, hsc, hcr⟩ => ?_
        by_cases hx3 : InRegion (rt + 64#64 + BitVec.ofNat 64 (4 * avs.length))
            (c.toNat - (rt + 64#64 + BitVec.ofNat 64 (4 * avs.length)).toNat) x
        · exact Owns.left (Owns.region hx3)
        · refine Owns.right ?_
          by_cases hx4 : InRegion c (8 * (BitVec.ofNat 64 v.ctors.length :: cw).length) x
          · exact Owns.left (Owns.ent (words64_region _ _ (by simp; have := rt'.isLt; omega)) (Owns.region hx4))
          · refine Owns.right (Owns.region ?_)
            have h1 := rt.isLt
            have h2 := rt'.isLt
            have h3 := c.isLt
            have h4 := x.isLt
            have hR : (rt + 64#64).toNat = (rt.toNat + 64) % 2 ^ 64 := by
              rw [BitVec.toNat_add]; rfl
            simp only [List.length_cons] at hx4 hcr
            by_cases hw : rt.toNat + 64 < 2 ^ 64
            · exfalso; omega
            have hR' : (rt + 64#64).toNat = rt.toNat + 64 - 2 ^ 64 := by omega
            have hst : (rt + 64#64 + BitVec.ofNat 64 (4 * avs.length)).toNat = (rt + 64#64).toNat + 4 * avs.length :=
              add_toNat_of_lt (by omega)
            have he : (c + BitVec.ofNat 64 (8 + 8 * cw.length)).toNat = c.toNat + (8 + 8 * cw.length) :=
              add_toNat_of_lt (by omega)
            simp only [InRegion] at hx hx2 hx3 hx4 ⊢
            have hXN : x.toNat < rt.toNat := by
              by_cases hc : rt.toNat ≤ x.toNat
              · rw [sub_toNat_of_le hc] at hx
                omega
              · omega
            rw [sub_toNat_of_lt hXN] at hx
            rw [sub_toNat_of_le (by omega)] at hx2
            rw [hst] at hx3 hsc
            rw [sub_toNat_of_le (by rw [hst]; omega), hst] at hx3
            rw [sub_toNat_of_le (by omega)] at hx4
            rw [sub_toNat_of_le (by rw [he]; omega), he]
            omega

end ConLecheX86.Prove.F11.G4.P4
