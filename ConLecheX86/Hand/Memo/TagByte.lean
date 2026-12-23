import ConLecheX86.Hand.Kept.ImView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.TagByte

/-- What is left of `n` bytes at `a` without byte `j`. -/
def hole (a : BitVec 64) (n j : Nat) : SepProp :=
  memRegion a j ∗ memRegion (a + BitVec.ofNat 64 (j + 1)) (n - (j + 1))

theorem region_byte {a : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion (a + BitVec.ofNat 64 j) 1 ∗ hole a n j := by
  unfold hole
  have e1 := memRegion_split a (j + 1) (n - (j + 1)) (by omega)
  have e2 := memRegion_split a j 1 (by omega)
  rw [show j + 1 + (n - (j + 1)) = n by omega] at e1
  rw [e1, e2]
  ac_rfl

theorem byte_region (a : BitVec 64) (b : BitVec 8) : (a ↦₈ b) ⊢ memRegion a 1 := by
  rw [← pointsToBytes_singleton]
  exact pointsToBytes_memRegion a [b]

/-- The byte put back, whatever it is. -/
theorem byte_back {a ea : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64) (he : ea = a + BitVec.ofNat 64 j)
    (b : BitVec 8) : (ea ↦₈ b) ∗ hole a n j ⊢ memRegion a n := by
  rw [region_byte hj hn, he]
  exact sepConj_mono_left (byte_region _ b)

open ConLecheX86.F2.Prove.Kept.MemoTable

/-- **A slot of the first table by its number**: the number `J` of any hash is below `2^19` and `J` times 32 is a slot's byte
offset. -/
theorem idx1 {m : TblImg} (hg : TblGeom m) (hl : m.ws.length ≤ 2097152) (h : BitVec 64) :
    (h &&& (m.mask >>> 5)).toNat < 524288 ∧ ((h &&& (m.mask >>> 5)) <<< 5).toNat % 32 = 0 ∧
      ((h &&& (m.mask >>> 5)) <<< 5).toNat + 32 ≤ 8 * m.ws.length := by
  have h1 := hg.2.1
  have h2 := hg.2.2.1
  simp only [keptMemoW, instW] at h1 h2
  have hj : (h &&& (m.mask >>> 5)).toNat ≤ m.mask.toNat / 32 := by
    rw [BitVec.toNat_and]
    refine Nat.le_trans Nat.and_le_right ?_
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.le_refl _
  have e : ((h &&& (m.mask >>> 5)) <<< 5).toNat = 32 * (h &&& (m.mask >>> 5)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [e]
  generalize (h &&& (m.mask >>> 5)).toNat = J at hj ⊢
  omega

/-- **A slot of the second table by its number.** -/
theorem idx2 {m : TblImg} (hg : TblGeom m) (hl : m.ws.length ≤ 2097152) (h : BitVec 64) :
    (h &&& (m.mask2 >>> 6)).toNat < 262144 ∧ ((h &&& (m.mask2 >>> 6)) <<< 6).toNat % 64 = 0 ∧
      ((h &&& (m.mask2 >>> 6)) <<< 6).toNat + 64 ≤ 8 * m.ws2.length := by
  have h1 := hg.2.2.2.1
  have h2 := hg.2.2.2.2.1
  have h3 := hg.2.2.2.2.2.2.1
  simp only [keptMemoW2, inst2W] at h1 h2
  have hj : (h &&& (m.mask2 >>> 6)).toNat ≤ m.mask2.toNat / 64 := by
    rw [BitVec.toNat_and]
    refine Nat.le_trans Nat.and_le_right ?_
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.le_refl _
  have e : ((h &&& (m.mask2 >>> 6)) <<< 6).toNat = 64 * (h &&& (m.mask2 >>> 6)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [e]
  generalize (h &&& (m.mask2 >>> 6)).toNat = J at hj ⊢
  omega

/-- The byte put back in a memory. -/
theorem sat_back {m : DataMem} {P F : SepProp} {a ea : BitVec 64} {n j : Nat} {b : BitVec 8} (hm : m ⊨ P) (hj : j < n)
    (hn : n ≤ 2 ^ 64) (he : ea = a + BitVec.ofNat 64 j) (hP : P ⊢ ((ea ↦₈ b) ∗ hole a n j) ∗ F) : m ⊨ memRegion a n ∗ F :=
  SepProp.Satisfies.mono (sepConj_mono_left (byte_back hj hn he b)) (SepProp.Satisfies.mono hP hm)

variable [XHost]

/-- The byte `j` of an array of any bytes taken out, with the value it has. -/
theorem wpS_byte {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a ea : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64)
    (he : ea = a + BitVec.ofNat 64 j) (hP : P ⊢ memRegion a n ∗ F)
    (h : ∀ b : BitVec 8, wpS p Q E s (SepProp.Satisfies ((ea ↦₈ b) ∗ hole a n j ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono hP hm
  rw [region_byte hj hn, sepConj_assoc] at h1
  obtain ⟨bs, hbs, h2⟩ := sat_region_bytes (by decide) h1
  obtain ⟨b, rfl⟩ : ∃ b, bs = [b] := by
    match bs, hbs with
    | [b], _ => exact ⟨b, rfl⟩
  rw [pointsToBytes_singleton, ← he] at h2
  exact h b m h2

/-- The memory of a run with the atoms `A` in front. -/
theorem wpS_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P A F : SepProp} (hP : P ⊢ A ∗ F)
    (h : wpS p Q E s (SepProp.Satisfies (A ∗ F))) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono hP hm) h

end ConLecheX86.F2.Prove.Kept.TagByte
