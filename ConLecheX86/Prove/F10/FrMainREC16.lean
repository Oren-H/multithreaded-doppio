import ConLecheX86.Prove.F10.FrMainCutsC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs biInitC BiCells HCells RoCells HRel NameW2 boolW)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderImg OrderCells OrderAcc ofOrder nflag KeyFlags)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMain (b0 b1 b1f b2 b3 code code_eq_text)

variable [XHost]

/-! ## Opening a callee's post -/

theorem fm_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {C : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, C a) ∗ F))) := by
  intro m hm
  obtain ⟨h1, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  exact h a m ⟨h1, hh, hk⟩

theorem fm_openP {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F C : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨h1, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h hh.1 m ⟨h1, hh.2, hk⟩

omit [XHost] in
/-- The reservation of a callee (`d ≤ D`) at the top of the caller's grant. -/
theorem stk_split (r : BitVec 64) {d D : Nat} (hd : d ≤ D) (hD : D < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 D) D = memRegion (r - BitVec.ofNat 64 d) d ∗ memRegion (r - BitVec.ofNat 64 D) (D - d) :=
  memRegion_split_top hd hD

/-- A callee's reservation `d1` at the top of the grant `D` traded for the next callee's `d2`. -/
theorem stk_swap {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (r : BitVec 64) {d1 d2 D : Nat} (h1 : d1 ≤ D) (h2 : d2 ≤ D) (hD : D < 2 ^ 64) {M G : SepProp}
    (hent : M ⊢ memRegion (r - BitVec.ofNat 64 d1) d1 ∗ (memRegion (r - BitVec.ofNat 64 D) (D - d1) ∗ G))
    (h : wpS p Q E s (Satisfies (memRegion (r - BitVec.ofNat 64 d2) d2 ∗
      (memRegion (r - BitVec.ofNat 64 D) (D - d2) ∗ G)))) :
    wpS p Q E s (Satisfies M) := by
  intro m hm
  apply h m
  have hm' := Satisfies.mono hent hm
  rw [← sepConj_assoc, ← stk_split r h1 hD] at hm'
  rw [← sepConj_assoc, ← stk_split r h2 hD]
  exact hm'

end ConLecheX86.Prove.F10.FrMainC16
