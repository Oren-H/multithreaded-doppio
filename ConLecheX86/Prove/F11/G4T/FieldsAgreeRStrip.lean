import ConLecheX86.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.Prove.F11.G4.P1Spec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11

variable (T : TierI) [XHost]

/-- A fact of the memory, taken to the context. -/
theorem wpS_of_sat {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (hφ : ∀ m, m ⊨ P → φ) (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := fun m hm => h (hφ m hm) m hm

/-- A read-only copy of the CX's MS (for `ib_tmaj_at`). -/
theorem ms_copy {c : Cx} {F : SepProp} {m : Mem 64} (h : m ⊨ c.cells ∗ F) :
    m ⊨ msRO (cxMS c.cw) c.ms ∗ (c.cells ∗ F) := by
  have h1 : m ⊨ c.cells ∗ (c.cells ∗ F) := sat_dup (ro_cells c) h
  have hsplit : c.cells ⊢ msRO (cxMS c.cw) c.ms ∗
      (⌜RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗
        (c.cx ↦₆₄ᵣ* c.cw) ∗ ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗
        HsRO (cxFvs c.cw) c.fvs ∗ NfsTblRO (cxEs c.cw) c.es ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord)) := by
    simp only [Cx.cells]; xent
  have h2 := Satisfies.mono (sepConj_mono_left hsplit) h1
  exact sat_drop (⌜RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗
        (c.cx ↦₆₄ᵣ* c.cw) ∗ ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗
        HsRO (cxFvs c.cw) c.fvs ∗ NfsTblRO (cxEs c.cw) c.es ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord)) h2
    (by xent)

/-- An existential in the middle of a memory assertion, taken to the context. -/
theorem wpS_ex2 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {C : α → SepProp}
    (h : ∀ v, wpS p Q E s (Satisfies (A ∗ (C v ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ v, C v) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists] at hm
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := hm
  exact h v m ⟨hh, hv, hk⟩

/-- **The strip's list did not wrap** (from the memory: the list and its pad, the free room above the new top,
and 8 other owned bytes). -/
theorem strip_nowrap {m : Mem 64} {S base top lim x : BitVec 64} {tys : List Handle} {F : SepProp}
    (hn : tys.length < 2 ^ 32) (htl : top.toNat ≤ lim.toNat)
    (hm : m ⊨ (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ IbList top (G0.cells32 tys) ∗
        memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
        (memRegion x 8 ∗ F)) :
    top.toNat + round8 (4 * tys.length) < 2 ^ 64 := by
  have h4 : 4 * tys.length ≤ round8 (4 * tys.length) := by unfold round8; omega
  have hr : round8 (4 * tys.length) < 2 ^ 64 := by unfold round8; omega
  have hlist : IbList top (G0.cells32 tys) ∗
      memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length) ⊢
      memRegion top (round8 (4 * tys.length)) := by
    rw [show round8 (4 * tys.length) = 4 * tys.length + (round8 (4 * tys.length) - 4 * tys.length) by omega,
      memRegion_split _ _ _ (by omega), Nat.add_sub_cancel_left]
    have hl : (G0.cells32 tys).length = tys.length := by simp [G0.cells32]
    have := words32_region top (G0.cells32 tys) (by rw [hl]; omega)
    rw [hl] at this
    exact sepConj_mono_left this
  have hm2 : m ⊨ memRegion top (round8 (4 * tys.length)) ∗
      (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ (memRegion x 8 ∗ F)) :=
    Satisfies.mono (entails_trans (show _ ⊢ (IbList top (G0.cells32 tys) ∗
      memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
      (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ (memRegion x 8 ∗ F)) by xent)
      (sepConj_mono_left hlist)) hm
  simp only [IbRoom] at hm2
  exact no_wrap hr htl (Satisfies.mono (by xent) hm2) (Satisfies.mono (by xent) hm2) (Satisfies.mono (by xent) hm2)

/-- A class as the context carries it (`TmLive`) is as `ib_tmaj_at` asks (`P1.TmLive`: name and level list). -/
theorem tmLive_P1 {st : Store} {M : TargetMajor} (h : TmLive st M) : G4.P1.TmLive st M := ⟨h.2.2.2, h.1⟩

end ConLecheX86.Prove.F11.G4T.FieldsAgree
