import ConLecheX86.FlushCone.Cap16.TopValueInv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopValue

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

variable [XHost]

/-! ## The cut's memory, opened and closed -/

section Body

variable {V : Tables} {x : PromoArgs V} {R : SepProp} {ra : Int64} {t s0 : MachineData}
  {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
  {extra : Ghost V → MachineData → Prop}

/-- The spatial part of `BodyMem` at the ghost `gh`. -/
abbrev Spat (x : PromoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (Top.Mem x gh t.regs.r15.toBitVec t.regs.r14.toBitVec (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗ R)

theorem sat_body {m : DataMem} (hm : m ⊨ BodyMem x R ra t s0 cur hsCur extra) :
    ∃ gh : Ghost V, (Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi) ∧
      m ⊨ Spat x R ra t gh := by
  obtain ⟨h, ⟨gh, hh⟩, hk⟩ := hm
  have hh' : (⌜Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
      Spat x R ra t gh).holds h := hh
  rw [pure_sepConj] at hh'
  exact ⟨gh, hh'.1, h, hh'.2, hk⟩

theorem sat_close_body {m : DataMem} (gh : Ghost V)
    (hφ : Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi)
    (hm : m ⊨ Spat x R ra t gh) : m ⊨ BodyMem x R ra t s0 cur hsCur extra := by
  obtain ⟨h, hh, hk⟩ := hm
  have hh' : (⌜Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
      Spat x R ra t gh).holds h := by
    rw [pure_sepConj]; exact ⟨hφ, hh⟩
  exact ⟨h, ⟨gh, hh'⟩, hk⟩

theorem wpS_body {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ gh : Ghost V, (Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi) →
      wpS p Q E s (Satisfies (Spat x R ra t gh))) :
    wpS p Q E s (Satisfies (BodyMem x R ra t s0 cur hsCur extra)) :=
  fun m hm => let ⟨gh, hφ, hm'⟩ := sat_body hm; h gh hφ m hm'

end Body

/-- The pure part and the four witnesses of `cap_promote_field`'s post, opened. -/
theorem sat_open4 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  obtain ⟨h1, h2, hd, hu, ha, hrest⟩ := hh
  obtain ⟨h3, h4, hd2, hu2, hb, hrest2⟩ := hrest
  obtain ⟨h5, h6, hd3, hu3, hex, hf⟩ := hrest2
  obtain ⟨a, b, c, d, hpc⟩ := hex
  have hpc' : (⌜φ a b c d⌝ ∗ C a b c d).holds h5 := hpc
  rw [pure_sepConj] at hpc'
  exact ⟨a, b, c, d, hpc'.1, h, ⟨h1, h2, hd, hu, ha, h3, h4, hd2, hu2, hb, h5, h6, hd3, hu3, hpc'.2, hf⟩, hk⟩

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

/-! ## The call's ghost and its frame -/

theorem addr20 (eb : BitVec 64) (i : Nat) :
    eb + BitVec.ofNat 64 (4 * valJ i) = eb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 20 := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; unfold valJ; omega

theorem rsp40 (r : BitVec 64) (hr : 40 ≤ r.toNat) :
    (r - BitVec.ofNat 64 frame).toNat = r.toNat - 40 := by
  have := r.isLt
  simp only [frame, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem rsp48 (r : BitVec 64) (hr : 48 ≤ r.toNat) :
    (r - BitVec.ofNat 64 frame - 8#64).toNat = (r - BitVec.ofNat 64 frame).toNat - 8 := by
  rw [rsp40 r (by omega)]
  have := r.isLt
  simp only [frame, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-! ## The region -/

end ConLecheX86.Prove.Cap16.TopValue
