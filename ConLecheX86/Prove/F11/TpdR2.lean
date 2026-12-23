import ConLecheX86.Prove.F11.TpdForm
import ConLecheX86.Prove.F11.PartKLend

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.PartTpd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)

variable (T : TierI)

/-! ## The model's steps at the two cuts (lemmas about runs of the model only) -/

namespace R2

theorem zx_toNat {u : BitVec 32} : (BitVec.setWidth 64 u).toNat = u.toNat := by
  have := u.isLt
  simp only [BitVec.toNat_setWidth]; omega

theorem getD_toNat {vs : List (BitVec 32)} {ds : List Nat} (h : vs.map BitVec.toNat = ds) (i : Nat) :
    (vs.getD i 0#32).toNat = ds.getD i 0 := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? <;> rfl

/-! ## The memory at a cut with the three u32 lists opened -/

variable [XHost]

/-- The three u32 lists' words (ds, pfvs, eds). -/
abbrev L3 := List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

omit [XHost] in
theorem shape9 (A B C D E F G H I : SepProp) (φ1 φ2 φ3 φ4 : Prop) :
    (A ∗ B ∗ C ∗ ((⌜φ1⌝ ∗ D ∗ (⌜φ2⌝ ∗ E) ∗ (⌜φ3⌝ ∗ F) ∗ G ∗ H) ∗ (⌜φ4⌝ ∗ I))) =
      ⌜φ1⌝ ∗ ⌜φ2⌝ ∗ ⌜φ3⌝ ∗ ⌜φ4⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I) := by ac_rfl

omit [XHost] in
theorem weaken_cell {m : DataMem} {P Q : SepProp} {a v : BitVec 64} (hm : m ⊨ P) (h : P ⊢ (a ↦₆₄ v) ∗ Q) :
    m ⊨ memRegion a 8 ∗ Q :=
  SepProp.Satisfies.mono (SepProp.entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))) hm

theorem wpS_sepEx {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_entD {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem wpS_pure0 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end R2

variable [XHost]

end ConLecheX86.Prove.F11.PartTpd
