import ConLecheX86.Prove.F7.IotaRecC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRec.RC

open ConLecheX86.Prove.F7

section Deq

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- An exit of the piece to a cut of region C is one of its region's target. -/
theorem nidx_lift {ι : Type} {C : Cuts ι} {T : MachineState → Prop} {p : Nat} {a : Int64} {s : MachineData}
    {M : DataMem → Prop} (h : ExitS (fun a s' => Runs a s' T) a s M) :
    ExitS (fun a s' => Runs a s' (C.Tgt T p)) a s M :=
  fun m hm => Runs.mono (h m hm) (fun _ h => Or.inl h)

omit [XHost] in
/-- A spine's argument list is at most as long as its head's handle (every `app` step goes to a smaller
handle). -/
theorem nidx_args_len {st : Store} : ∀ (h : Nat) {acc L : List Handle},
    Red.appArgsAccS st h acc = some L → L.length ≤ h + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc L hL
    rw [Red.appArgsAccS] at hL
    split at hL
    · rename_i f a _
      split at hL
      · rename_i hf
        have hf' := Nat.lt_iff_add_one_le.1 hf
        have := ih f hf hL
        simp only [List.length_cons] at this
        omega
      · cases hL
    · cases hL
      omega
    · cases hL

omit [XHost] in
theorem nidx_pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (SepProp.entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h
  exact h

omit [XHost] in
theorem nidx_words32_region (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (cs.length + 1) = 4 + 4 * cs.length by omega,
      memRegion_split a 4 (4 * cs.length) (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (nidx_pts32_region a w) (ih (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
theorem nidx_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The stack area at a lower top. -/
theorem nidx_area {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat) (h2 : r'.toNat ≤ r.toNat) :
    StackArea lo r' := by
  obtain ⟨_, hr, hw⟩ := h
  exact ⟨h1, by omega, hw.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)⟩

omit [XHost] in
/-- Replace a part `A` of an assertion by a weaker `B`. -/
theorem deqmin_rep {P Q A B F : SepProp} (h : A ⊢ B) (h1 : P ⊢ A ∗ F) (h2 : B ∗ F ⊢ Q) : P ⊢ Q :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h) h2)

/-- The stack area up to a lower cell. -/
theorem deqmin_area {lo r r' : BitVec 64} (ha : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat)
    (h2 : r'.toNat ≤ r.toNat) : StackArea lo r' := by
  obtain ⟨_, h8, hw⟩ := ha
  refine ⟨h1, by omega, hw.within ?_⟩
  rw [BitVec.sub_self, BitVec.toNat_zero]; omega

omit [XHost] in
/-- Any assertion beside the caller's frame weakens to `anyHeap`. -/
theorem deqmin_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- A `u32` cell covers its 4 bytes. -/
theorem deqmin_pts32 (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (SepProp.entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h
  exact h

omit [XHost] in
/-- `u32` cells cover their bytes. -/
theorem deqmin_w32 (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    BufCells a cs ⊢ memRegion a (4 * cs.length) := by
  unfold BufCells
  induction cs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (cs.length + 1) = 4 + 4 * cs.length by omega,
      memRegion_split a 4 (4 * cs.length) (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (deqmin_pts32 a w) (ih (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
theorem deqmin_cat {a c : BitVec 64} {i j : Nat} (hc : a + BitVec.ofNat 64 i = c) (hij : i + j ≤ 2 ^ 64) :
    memRegion a (i + j) = memRegion a i ∗ memRegion c j := by
  rw [← hc, memRegion_split a i j hij]

omit [XHost] in
theorem deqmin_ok_ent {Xc Y : SepProp} {sp lb mb : BitVec 64}
    (hreg : Xc ∗ memRegion lb (mb.toNat - lb.toNat) ⊢ memRegion sp (mb.toNat - sp.toNat)) :
    Xc ∗ memRegion lb (mb.toNat - lb.toNat) ∗ Y ⊢ memRegion sp (mb.toNat - sp.toNat) ∗ Y := by
  rw [← sepConj_assoc]; exact sepConj_mono_left hreg

omit [XHost] in
/-- `(a << 32) | b` of two 32-bit values. -/
theorem deqmin_shl_or (a b : BitVec 64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((a <<< 32) ||| b).toNat = b.toNat + 2 ^ 32 * a.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  omega

/-- A step under a weaker memory. -/
theorem deqmin_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

end Deq

end ConLecheX86.Prove.F7.IotaRec.RC
